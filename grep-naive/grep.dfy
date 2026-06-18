/*  
 * This is the skeleton for the grep utility.
 * In this folder you should include a grep utility based
 * on the "naive" string matching algorithm.
 *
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

// Returns -1 if word not found, otherwise the position of the first occurrence
method Grep(word: seq<byte>, buffer: seq<byte>) returns (pos: int32)
  requires ValidBufferSize(|buffer|)
  // pos < 0 iff no match exists anywhere in buffer
  ensures pos < 0 <==> !IsSubstring(word, buffer)
  ensures pos >= 0 ==> 0 <= pos as int <= |buffer| - |word|
  // Convenience: directly stated though implied by IsFirstOccurrence
  ensures pos >= 0 ==> MatchAt(word, buffer, pos as nat)
  // Strongest postcondition: guarantees no earlier match was skipped
  ensures pos >= 0 ==> IsFirstOccurrence(word, buffer, pos as nat)
{
  var i := 0;
  var file_len := |buffer|;
  var word_len  := |word|;

  if(file_len < word_len){
    return -1;
  }

  while(i <= file_len - word_len)
    invariant 0 <= i <= file_len - word_len + 1
    // All positions before i have been ruled out
    invariant forall index :: 0 <= index < i ==> !MatchAt(word[..], buffer, index)
  {
    var j := 0;
    var found_match := true;
    
    while(j < word_len)
      invariant 0 <= j <= word_len
      // The first j bytes of word match buffer at position i
      invariant MatchAt(word[..j], buffer, i)
    {
      if word[j] != buffer[i+j]
      {
        found_match := false;
        break;
      }
      j := j + 1;

    }
    // If found_match, word matches buffer at position i
    assert found_match ==> buffer[i..i+|word|] == word[..];
    if found_match{
      return i as int32;
    }
    
    i := i + 1;
  }

  return -1;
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
    calc{
      MergeLines(lines + [line]);
      ==
      (lines+[line])[0] + MergeLines((lines + [line])[1..]);
      ==
      lines[0] + MergeLines((lines + [line])[1..]);
      =={assert (lines + [line])[1..] == lines[1..] + [line];}
      lines[0] + MergeLines(lines[1..] + [line]);
    }
  }
}


method SplitIntoLines(buffer: seq<byte>) returns (lines: seq<seq<byte>>)
  // MergeLines is the key correctness property: no bytes are lost or invented
  ensures MergeLines(lines) == buffer
  ensures |buffer| == 0 ==> lines == []
  // Each line is structurally valid
  ensures forall i :: 0 <= i <= |lines| - 1 ==> IsLineValid(lines[i], i == |lines| - 1)
  // Enables GrepLines's requires in Main: combined with ReadFileIntoBuffer's ensures ValidBufferSize(|buffer|), this guarantees ValidBufferSize(|lines[i]|)
  ensures forall i :: 0 <= i <= |lines| - 1 ==> |lines[i]| <= |buffer|
{
  var i := 0;
  lines := [];
  var line := [];

  while i < |buffer|
    invariant 0 <= i <= |buffer|
    // Reconstructs our exact file progress up to index i
    invariant MergeLines(lines) + line == buffer[..i]
    // Current line being built has no newline yet
    invariant forall j :: 0 <= j < |line| ==> !IsNewLine(line[j])
    invariant forall j :: 0 <= j <= |lines| - 1 ==> IsLineValid(lines[j], false)
    invariant forall k :: 0 <= k < |lines| ==> |lines[k]| <= |buffer|
  {
    line := line + [buffer[i]];
    if IsNewLine(buffer[i])
    {
      LemmaMergeLinesAppend(lines, line);
      lines := lines + [line];
      line := [];
    }
    i := i + 1;

  }
  // Handle last line which may not end with \n (EOF)
  LemmaMergeLinesAppend(lines, line);
  if |line| > 0 {
    lines := lines + [line];
  }
}


// Wrapper to check if a line contains the word, returning true/false.
method LineContainsWord(word: seq<byte>, line: seq<byte>) returns (found: bool)
  requires ValidBufferSize(|line|)
  ensures found <==> IsSubstring(word, line)
{
  var pos := Grep(word, line);
  found := pos >= 0;
}


// Returns a sequence of the lines which contain the word
// Uses a ghost sequence of indices to formally specify order preservation (line content alone cannot distinguish duplicate lines)
method GrepLines(word: seq<byte>, lines: seq<seq<byte>>) returns (matching_lines: seq<seq<byte>>, ghost matching_indices: seq<nat>)
  requires forall i :: 0 <= i < |lines| ==> ValidBufferSize(|lines[i]|)
  // Correctness: every returned line contains the word
  ensures forall i :: 0 <= i < |matching_lines| ==> IsSubstring(word, matching_lines[i])
  // Completeness: no matching line was missed
  ensures forall i :: 0 <= i < |lines| ==> (IsSubstring(word, lines[i]) <==> i in matching_indices)
  // Order preservation: indices are strictly increasing (same order as input)
  ensures forall i, j :: 0 <= i < j < |matching_indices| ==> matching_indices[i] < matching_indices[j]
  ensures |matching_lines| == |matching_indices|
  ensures forall i :: 0 <= i < |matching_indices| ==> matching_indices[i] < |lines|
  // Each result line is exactly the line at the corresponding index
  ensures forall i :: 0 <= i < |matching_lines| ==> matching_lines[i] == lines[matching_indices[i]]
{
  var i := 0;
  matching_indices := [];
  matching_lines := [];

  while i < |lines|
    invariant 0 <= i <= |lines|
    invariant |matching_lines| == |matching_indices|
    // Indices seen so far
    invariant forall j :: 0 <= j < |matching_indices| ==> matching_indices[j] < i
    // Strictly increasing
    invariant forall j, k :: 0 <= j < k < |matching_indices| ==> matching_indices[j] < matching_indices[k]
    // Completeness holds for all lines seen so far
    invariant forall j :: 0 <= j < i ==> (IsSubstring(word, lines[j]) <==> j in matching_indices)
    // Content correct
    invariant forall j :: 0 <= j < |matching_lines| ==> matching_lines[j] == lines[matching_indices[j]]
  {
    var found_word := LineContainsWord(word, lines[i]);
    if found_word {
      matching_lines := matching_lines + [lines[i]];
      matching_indices := matching_indices + [i];
    }
    i := i + 1;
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

method ReadFileIntoBuffer(filename: array<char>, ghost env:HostEnvironment) returns (ok: bool, buffer: seq<byte>)
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
  ensures ValidBufferSize(|buffer|)
  ensures ok  ==> env.ok.ok()
  // On failure, buffer is empty
  ensures !ok ==> buffer == []
{
  ok := true;
  buffer := [];

  var file_exists := FileStream.FileExists(filename, env);
  if(!file_exists){
    print "File not found: " + filename[..] + "\n";
    ok := false;
    return;
  }

  var file_length_ok, target_file_len := FileStream.FileLength(filename, env);
  if(!file_length_ok){
    print "Couldn't get file length: " + filename[..] + "\n";
    ok := false;
    return;
  }

  var open_ok, filestream := FileStream.Open(filename, env);
  if(!open_ok){
    print "Failed to open file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  var array_buffer := new byte[target_file_len];
  var read_ok := filestream.Read(0, array_buffer, 0, target_file_len);
  if(!read_ok){
    print "Failed to read file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  buffer := array_buffer[..];
}

method {:main} Main(ghost env:HostEnvironment)
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
{
  var num_args := HostConstants.NumCommandLineArgs(env);

  if num_args < 3 {
    print "Expected usage: grep.exe [-p] <word> <file>\n";
    return;
  }

  // -p flag: print position of first match (YES/NO mode)
  // default: print all matching lines (Unix grep mode)
  var position_mode := false;
  var word_arg_idx  : uint64 := 1;
  var file_arg_idx  : uint64 := 2;

  var first_arg := HostConstants.GetCommandLineArg(1, env);
  if first_arg[..] == ['-', 'p'] {
    if num_args < 4 {
      print "Expected usage: grep.exe -p <word> <file>\n";
      return;
    }
    position_mode := true;
    word_arg_idx  := 2;
    file_arg_idx  := 3;
  }

  var search_word := HostConstants.GetCommandLineArg(word_arg_idx, env);
  var filename    := HostConstants.GetCommandLineArg(file_arg_idx, env);

  if !ValidSearchWord(search_word[..])
  {
    print "Invalid search word: " + search_word[..] + "\n";
    return;
  }

  var word_bytes := CharSeqToByteSeq(search_word[..]);
  LemmaCharByteRoundtrip(search_word[..]); // sanity check: conversion is lossless
  
  var ok, buffer := ReadFileIntoBuffer(filename, env);
  if ! ok{
    return;
  }

  if position_mode{
    var found_position := Grep(word_bytes, buffer);
    if found_position  >= 0{
      print "YES: ", found_position, "\n";
    }
    else{
      print "NO\n";
    }
  }
  else{
    var lines := SplitIntoLines(buffer);

    // matching_indices is ghost (discarded at runtime, used only for verification)
    var matching_lines, _ := GrepLines(word_bytes, lines);
    PrintMatchingLines(matching_lines);
  }

}
