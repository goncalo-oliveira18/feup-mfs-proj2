/* * This file contains specification predicates, lemmas, and IO utilities 
 * originally defined in the naive grep implementation that are reused 
 * here by the Knuth-Morris-Pratt framework.
 */
 
include "Io.dfy"

ghost predicate ValidBufferSize(len: int)
{
  0 <= len < 0x80000000
}

// Ensures safe char->byte cast: all characters are valid ASCII
predicate ValidSearchWord(chars: seq<char>)
{
  forall i :: 0 <= i < |chars| ==> chars[i] as int < 256
}

// True when word appears in buffer starting exactly at pos
ghost predicate MatchAt(word: seq<byte>, buffer: seq<byte>, pos: nat)
{
  pos + |word| <= |buffer| && word == buffer[pos .. pos + |word|]
}

// True when word appears anywhere in buffer
ghost predicate IsSubstring(word: seq<byte>, buffer: seq<byte>)
{
  exists i :: 0 <= i <= |buffer| - |word| && MatchAt(word, buffer, i)
}


// Strongest correctness property for Grep: pos is a match and no earlier match exists
ghost predicate IsFirstOccurrence(word: seq<byte>, buffer: seq<byte>, pos: nat)
{
  MatchAt(word, buffer, pos) &&
  forall i :: 0 <= i < pos ==> !MatchAt(word, buffer, i)
}

ghost predicate IsOrdered(sequence: seq<nat>)
{
  forall i, j :: 0 <= i < j < |sequence| ==> sequence[i] < sequence[j]
}

predicate IsNewLine(b: byte) { b == '\n' as byte }

// A valid line has no internal newlines; non-last lines must end with \n (last line may or may not end with \n)
ghost predicate IsLineValid(line: seq<byte>, isLastLine: bool)
{
  |line| > 0 &&
  // No byte before the last byte can ever be a newline
  (forall j :: 0 <= j < |line| - 1 ==> !IsNewLine(line[j])) &&
  // If it's not the last line, the last byte must be a newline
  (!isLastLine ==> IsNewLine(line[|line| - 1]))
}

// Concatenates all lines back into a flat byte sequence
// Used as the correctness spec for SplitIntoLines: MergeLines(lines) == buffer
ghost function MergeLines(lines: seq<seq<byte>>): seq<byte>
{
  if |lines| == 0 then [] else lines[0] + MergeLines(lines[1..])
}

// Required by SplitIntoLines to prove MergeLines(lines) == buffer when appending one line at a time in the loop
// (Necessary because MergeLines evaluates recursively from left-to-right (head), while the loop accumulates lines by appending to the right (tail)
lemma LemmaMergeLinesAppend(lines: seq<seq<byte>>, line: seq<byte>)
  ensures MergeLines(lines + [line]) == MergeLines(lines) + line
{
  if |lines| > 0
  {
    calc {
      MergeLines(lines + [line]);
      ==
      (lines + [line])[0] + MergeLines((lines + [line])[1..]);
      ==
      lines[0] + MergeLines((lines + [line])[1..]);
      == { assert (lines + [line])[1..] == lines[1..] + [line]; }
      lines[0] + MergeLines(lines[1..] + [line]);
    }
  }
}


method PrintMatchingLines(lines: seq<seq<byte>>)
{
  var i := 0;
  while i < |lines|
    invariant 0 <= i <= |lines|
  {
    // Convert the raw byte array into a character string
    var text_line := ByteSeqToCharSeq(lines[i]);
    print text_line;
    i := i + 1;
  }
}

function CharSeqToByteSeq(chars: seq<char>): seq<byte>
  requires ValidSearchWord(chars)
{
  if |chars| == 0 then []
  else [chars[0] as byte] + CharSeqToByteSeq(chars[1..])
}

function ByteSeqToCharSeq(bytes: seq<byte>): seq<char>
{
  if |bytes| == 0 then []
  else [bytes[0] as char] + ByteSeqToCharSeq(bytes[1..])
}

// Formal proof that CharSeqToByteSeq and ByteSeqToCharSeq are inverses
// Dafny proves this automatically from the function definitions
lemma LemmaCharByteRoundtrip(chars: seq<char>)
  requires ValidSearchWord(chars)
  ensures ByteSeqToCharSeq(CharSeqToByteSeq(chars)) == chars
{}


method ReadFileIntoBuffer(filename: array<char>, ghost env: HostEnvironment) returns (ok: bool, buffer: seq<byte>)
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
  ensures ValidBufferSize(|buffer|)
  ensures ok ==> env.ok.ok()
  // On failure, buffer is empty
  ensures !ok ==> buffer == []
{
  ok := true;
  buffer := [];

  var file_exists := FileStream.FileExists(filename, env);
  if (!file_exists) {
    print "File not found: " + filename[..] + "\n";
    ok := false;
    return;
  }

  var file_length_ok, target_file_len := FileStream.FileLength(filename, env);
  if (!file_length_ok) {
    print "Couldn't get file length: " + filename[..] + "\n";
    ok := false;
    return;
  }

  var open_ok, filestream := FileStream.Open(filename, env);
  if (!open_ok) {
    print "Failed to open file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  var array_buffer := new byte[target_file_len];
  var read_ok := filestream.Read(0, array_buffer, 0, target_file_len);
  if (!read_ok) {
    print "Failed to read file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  buffer := array_buffer[..];
}