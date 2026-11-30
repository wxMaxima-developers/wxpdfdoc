/*
** Name:        malformedinput.cpp
** Purpose:     Automated tests: wxPdfDocument must survive malformed input
** Author:      wxPdfDocument contributors
** Created:     2026-11-30
** Copyright:   (c) 2026 wxPdfDocument contributors
** Licence:     wxWindows licence
** SPDX-License-Identifier: LGPL-3.0+ WITH WxWindows-exception-3.1
*/

// wxPdfDocument reads data it can't trust: PDF files to import pages from,
// font files and their metric files, images. These tests feed it damaged
// versions of such data, which used to make it read or write outside its
// buffers or dereference NULL pointers (found by the MSVC code analysis).
//
// Some of the old failures were crashes, which the tests catch directly.
// Others were reads a few bytes past a heap buffer, which only crash by
// chance; to see those, run the tests in a build with -fsanitize=address.
// Failed wxWidgets assertions (index out of range etc.) are counted as
// failures, too, since the library hit them on its way to reading outside an
// array.
//
// Usage: malformedinput [font directory]
// The font directory defaults to WXPDFDOC_TEST_FONTDIR (set by the build system).
// The exit code is the number of failed checks.

#include <wx/wxprec.h>

#ifndef WX_PRECOMP
#include <wx/wx.h>
#endif

#include <wx/dir.h>
#include <wx/ffile.h>
#include <wx/filename.h>
#include <wx/init.h>
#include <wx/mstream.h>
#include <wx/zstream.h>

#include <cstdio>
#include <string>

#include "wx/pdfdc.h"
#include "wx/pdfdoc.h"
#include "wx/pdffontmanager.h"
#include "wx/pdfparser.h"

#ifndef WXPDFDOC_TEST_FONTDIR
#define WXPDFDOC_TEST_FONTDIR "../lib/fonts"
#endif

// ----------------------------------------------------------------------------
// Minimal test harness
// ----------------------------------------------------------------------------

static int gs_failures = 0;
static int gs_checks = 0;
static int gs_asserts = 0;
static wxString gs_fontDir;

#define CHECK(cond) CheckImpl((cond), #cond, __FILE__, __LINE__)

static void
CheckImpl(bool ok, const char* expr, const char* file, int line)
{
  ++gs_checks;
  if (!ok)
  {
    ++gs_failures;
    std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", file, line, expr);
  }
}

// Counts failed assertions instead of showing them (or aborting)
static void
CountAssert(const wxString& file, int line, const wxString& func,
            const wxString& cond, const wxString& msg)
{
  wxUnusedVar(func);
  ++gs_asserts;
  std::fprintf(stderr, "%s:%d: assertion failed: %s %s\n",
               (const char*) file.utf8_str(), line,
               (const char*) cond.utf8_str(), (const char*) msg.utf8_str());
}

// Runs a test and checks that it triggered no assertion
#define RUN(test) RunImpl(test, #test)

static void
RunImpl(void (*test)(), const char* name)
{
  int assertsBefore = gs_asserts;
  test();
  if (gs_asserts != assertsBefore)
  {
    ++gs_failures;
    std::fprintf(stderr, "%s: %d assertion(s) failed\n", name, gs_asserts - assertsBefore);
  }
}

static std::string
Decode(const unsigned char* data, size_t length)
{
  wxMemoryOutputStream encoded;
  encoded.Write(data, length);
  wxMemoryInputStream in(encoded);
  wxMemoryOutputStream out;
  wxPdfLzwDecoder* decoder = new wxPdfLzwDecoder();
  decoder->Decode(&in, &out);
  delete decoder;
  wxStreamBuffer* buffer = out.GetOutputStreamBuffer();
  return std::string((const char*) buffer->GetBufferStart(), buffer->GetBufferSize());
}

// Packs codes into the bit stream an LZW decoder expects: 9 bits each
// (enough for the short sequences used here), most significant bit first.
static std::string
PackCodes9(const int* codes, size_t count)
{
  std::string bytes;
  unsigned int bits = 0;
  int bitCount = 0;
  for (size_t j = 0; j < count; ++j)
  {
    bits = (bits << 9) | (unsigned int) codes[j];
    bitCount += 9;
    while (bitCount >= 8)
    {
      bytes += (char) ((bits >> (bitCount - 8)) & 0xff);
      bitCount -= 8;
    }
  }
  if (bitCount > 0)
  {
    bytes += (char) ((bits << (8 - bitCount)) & 0xff);
  }
  return bytes;
}

static std::string
DecodeCodes(const int* codes, size_t count)
{
  std::string packed = PackCodes9(codes, count);
  return Decode((const unsigned char*) packed.data(), packed.size());
}

static wxString
TempDir()
{
  wxString dir = wxFileName::CreateTempFileName(wxS("pdfdoctest"));
  wxRemoveFile(dir);
  wxFileName::Mkdir(dir);
  return dir;
}

static void
WriteFile(const wxString& name, const std::string& content)
{
  wxFFile file(name, wxS("wb"));
  file.Write(content.data(), content.size());
}

// ----------------------------------------------------------------------------
// LZW decoder (PDF filter LZWDecode)
// ----------------------------------------------------------------------------

// The example of the PDF specification (ISO 32000-1, 7.4.4.2) still decodes
static void
TestLzwSpecExample()
{
  static const unsigned char data[] = { 0x80, 0x0B, 0x60, 0x50, 0x22, 0x0C, 0x0C, 0x85, 0x01 };
  CHECK(Decode(data, sizeof(data)) == "-----A---B");
}

// Right after a clear-table code only single bytes are defined. The decoder
// used to accept any code there and, one code later, read the first byte of
// a string table entry that was empty.
static void
TestLzwUndefinedCodeAfterClear()
{
  static const int codes[] = { 256, 300, 258, 257 };
  std::string result = DecodeCodes(codes, sizeof(codes) / sizeof(codes[0]));
  CHECK(result.empty());
}

// A code beyond the next table entry can't be decoded either
static void
TestLzwUndefinedCode()
{
  static const int codes[] = { 256, 'A', 'B', 400, 'C', 257 };
  std::string result = DecodeCodes(codes, sizeof(codes) / sizeof(codes[0]));
  CHECK(result == "AB");
}

// ----------------------------------------------------------------------------
// Cross-reference streams of imported PDF files
// ----------------------------------------------------------------------------

// Builds a PDF file whose only cross-reference section is a stream with the
// given dictionary entries and 30 bytes of data, and tries to import it.
static int
ImportWithXRefStream(const wxString& dictEntries)
{
  std::string data(30, '\x01');
  std::string pdf = "%PDF-1.5\n";
  size_t xrefOffset = pdf.size();
  pdf += "1 0 obj\n<< /Type /XRef ";
  pdf += (const char*) dictEntries.utf8_str();
  pdf += wxString::Format(wxS(" /Length %d >>\nstream\n"), (int) data.size()).utf8_str();
  pdf += data;
  pdf += "\nendstream\nendobj\n";
  pdf += wxString::Format(wxS("startxref\n%d\n%%%%EOF\n"), (int) xrefOffset).utf8_str();

  wxString dir = TempDir();
  wxString fileName = dir + wxFileName::GetPathSeparator() + wxS("xref.pdf");
  WriteFile(fileName, pdf);

  wxPdfDocument doc;
  int pages = doc.SetSourceFile(fileName);
  wxRemoveFile(fileName);
  wxFileName::Rmdir(dir);
  return pages;
}

// Negative field widths used to let the bounds check pass while the fields
// were read far beyond the end of the stream data.
static void
TestXRefStreamNegativeWidth()
{
  CHECK(ImportWithXRefStream(wxS("/Size 2 /W [1 -100 200]")) == 0);
}

// A negative first object number used to index the cross-reference table
// before its start.
static void
TestXRefStreamNegativeIndex()
{
  CHECK(ImportWithXRefStream(wxS("/Size 2 /W [1 1 1] /Index [-5 3]")) == 0);
}

// An object count near INT_MAX used to make the parser try to allocate a
// table of that size.
static void
TestXRefStreamHugeSize()
{
  CHECK(ImportWithXRefStream(wxS("/Size 2 /W [1 1 1] /Index [0 2000000000]")) == 0);
}

// Missing or mistyped entries used to be dereferenced without a check
static void
TestXRefStreamMissingEntries()
{
  CHECK(ImportWithXRefStream(wxS("/Size 2")) == 0);
  CHECK(ImportWithXRefStream(wxS("/Size 2 /W 5")) == 0);
  CHECK(ImportWithXRefStream(wxS("/Size /Foo /W [1 1 1]")) == 0);
  CHECK(ImportWithXRefStream(wxS("/Size 2 /W [1 1 1] /Index [0]")) == 0);
}

// ----------------------------------------------------------------------------
// Fonts
// ----------------------------------------------------------------------------

// The CID-to-glyph map (.ctg file) of a font has two bytes for each character.
// A truncated one used to be read up to 128 kB past its end. The map is only
// read for fonts whose metrics file doesn't carry glyph numbers itself, i.e.
// fonts without subsetting support: the metrics file is changed accordingly.
static void
TestTruncatedCtgFile(const wxString& fontDir, const wxString& metrics,
                     const wxString& fontFile, const wxString& ctgFile)
{
  wxString dir = TempDir();
  wxString sep = wxFileName::GetPathSeparator();
  wxString xml;
  {
    wxFFile in(fontDir + sep + metrics);
    CHECK(in.ReadAll(&xml, wxConvUTF8));
  }
  xml.Replace(wxS("subsetting=\"enabled\""), wxS("subsetting=\"disabled\""));
  WriteFile(dir + sep + metrics, std::string(xml.utf8_str()));
  CHECK(wxCopyFile(fontDir + sep + fontFile, dir + sep + fontFile));
  // A valid zlib stream holding only the first ten bytes of a map
  wxMemoryOutputStream ctg;
  {
    wxZlibOutputStream zip(ctg);
    static const char start[10] = { 0, 0, 0, 1, 0, 2, 0, 3, 0, 4 };
    zip.Write(start, sizeof(start));
  }
  wxStreamBuffer* buffer = ctg.GetOutputStreamBuffer();
  WriteFile(dir + sep + ctgFile,
            std::string((const char*) buffer->GetBufferStart(), buffer->GetBufferSize()));

  wxString alias = wxS("Truncated") + fontFile;
  wxPdfFont font = wxPdfFontManager::GetFontManager()->RegisterFont(dir + sep + metrics, alias);
  CHECK(font.IsValid());
  wxPdfDocument doc;
  doc.AddPage();
  CHECK(doc.SetFont(alias, wxS(""), 12));
  doc.Cell(40, 10, wxS("abc"));
  doc.CloseAndGetBuffer();

  wxRemoveFile(dir + sep + metrics);
  wxRemoveFile(dir + sep + fontFile);
  wxRemoveFile(dir + sep + ctgFile);
  wxFileName::Rmdir(dir);
}

// OpenType font (wxPdfFontDataOpenTypeUnicode)
static void
TestTruncatedCtgFileOpenType()
{
  TestTruncatedCtgFile(gs_fontDir, wxS("GFSDidot.xml"), wxS("GFSDidot.z"), wxS("GFSDidot.ctg.z"));
}

// TrueType font (wxPdfFontDataTrueTypeUnicode)
static void
TestTruncatedCtgFileTrueType()
{
  TestTruncatedCtgFile(gs_fontDir, wxS("raghuhindi.xml"), wxS("RaghuHindi.z"), wxS("RaghuHindi.ctg.z"));
}

// ----------------------------------------------------------------------------
// Images
// ----------------------------------------------------------------------------

static bool
AddImage(const std::string& data, const wxString& mimeType)
{
  wxPdfDocument doc;
  doc.AddPage();
  wxMemoryInputStream stream(data.data(), data.size());
  return doc.Image(wxS("test"), stream, mimeType, 10, 10, 20, 20);
}

// Truncated images are rejected (and their signatures are compared with
// defined data, not with what happened to be on the stack)
static void
TestTruncatedImages()
{
  CHECK(!AddImage(std::string(), wxS("image/png")));
  CHECK(!AddImage(std::string("\x89PNG", 4), wxS("image/png")));
  CHECK(!AddImage(std::string("\x89PNG\x0D\x0A\x1A\x0A", 8), wxS("image/png")));
  CHECK(!AddImage(std::string(), wxS("image/jpeg")));
  CHECK(!AddImage(std::string("\xff\xd8", 2), wxS("image/jpeg")));
}

// ----------------------------------------------------------------------------
// wxPdfDC
// ----------------------------------------------------------------------------

// A spline with fewer than two points used to dereference NULL in release
// builds, where the assertions checking the number of points are no-ops.
// This test passes if it doesn't crash: passing too few points is the
// caller's mistake, which is still reported by a failed assertion. Without a
// display (as on CI servers) wxGTK's DC fails a few assertions of its own,
// so the assertions of this test aren't counted at all.
static void
TestSplineWithTooFewPoints()
{
  int assertsBefore = gs_asserts;
  wxPdfDocument doc;
  doc.AddPage();
  doc.BeginTemplate(0, 0, 100, 100);
  {
    wxPdfDC dc(&doc, 100, 100);
    dc.StartDoc(wxS("Spline"));
    dc.StartPage();
    wxPointList points;
    wxPoint p1(10, 10);
    wxPoint p2(50, 50);

    dc.DrawSpline(&points);
    points.Append(&p1);
    dc.DrawSpline(&points);

    // Two points are a straight line
    points.Append(&p2);
    dc.DrawSpline(&points);
    dc.EndPage();
    dc.EndDoc();
  }
  doc.EndTemplate();
  gs_asserts = assertsBefore;
}

// ----------------------------------------------------------------------------

int
main(int argc, char** argv)
{
  wxInitializer initializer(argc, argv);
  if (!initializer.IsOk())
  {
    std::fprintf(stderr, "Failed to initialize wxWidgets.\n");
    return 1;
  }
  wxSetAssertHandler(CountAssert);
  // The library reports malformed data with wxLogError; keep it quiet.
  wxLog::EnableLogging(false);

  gs_fontDir = (argc > 1) ? wxString(argv[1]) : wxString(wxS(WXPDFDOC_TEST_FONTDIR));

  RUN(TestLzwSpecExample);
  RUN(TestLzwUndefinedCodeAfterClear);
  RUN(TestLzwUndefinedCode);
  RUN(TestXRefStreamNegativeWidth);
  RUN(TestXRefStreamNegativeIndex);
  RUN(TestXRefStreamHugeSize);
  RUN(TestXRefStreamMissingEntries);
  RUN(TestTruncatedCtgFileOpenType);
  RUN(TestTruncatedCtgFileTrueType);
  RUN(TestTruncatedImages);
  RUN(TestSplineWithTooFewPoints);

  std::printf("%d checks, %d failures\n", gs_checks, gs_failures);
  return gs_failures;
}
