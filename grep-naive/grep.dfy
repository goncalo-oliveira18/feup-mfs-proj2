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

predicate ValidSearchWord(chars: seq<char>)
{
  forall i :: 0 <= i < |chars| ==> chars[i] as int < 256
}

ghost predicate MatchAt(word: seq<byte>, buffer: seq<byte>, pos: nat)
{
    pos + |word| <= |buffer| && word == buffer[pos .. pos + |word|]
}

ghost predicate IsSubstring(word: seq<byte>, buffer: seq<byte>)
{
    exists i :: 0 <= i <= |buffer| - |word| && MatchAt(word, buffer, i)
}

ghost predicate IsFirstOccurence(word: seq<byte>, buffer: seq<byte>, pos: nat)
{
  MatchAt(word, buffer, pos) && 
  forall i :: 0 <= i < pos ==> !MatchAt(word, buffer, i)
}

method Grep(word: seq<byte>, buffer: seq<byte>) returns (pos: int32)
  requires ValidBufferSize(|buffer|)
  ensures pos == -1 <==> !IsSubstring(word, buffer)
  ensures pos >= 0 <==> IsSubstring(word, buffer)
  ensures pos >= 0 ==> 0 <= pos as int <= |buffer| - |word|
  ensures pos >= 0 ==> MatchAt(word, buffer, pos as nat)
  ensures pos >= 0 ==> IsFirstOccurence(word, buffer, pos as nat)
{
  var i := 0;
  var file_len := |buffer|;
  var word_len  := |word|;

  if(file_len < word_len){
    return -1;
  }

  while(i <= file_len - word_len)
   invariant 0 <= i <= file_len - word_len + 1
    invariant forall index :: 0 <= index < i ==> !MatchAt(word[..], buffer, index)
  {
    var j := 0;
    var found_match := true;
    
    while(j < word_len)
      invariant 0 <= j <= word_len
      invariant MatchAt(word[..j], buffer, i)
    {
      if word[j] != buffer[i+j]
      {
        found_match := false;
        break;
      }
      assert word[..j + 1][..j] == word[..j];
      j := j + 1;

    }
    
    assert found_match ==> buffer[i..i+|word|] == word[..];
    if found_match{
      return i as int32;
    }
    
    i := i + 1;
  }

  return -1;
}

predicate IsNewLine(b: byte)
{
  b == 10
}

/*
predicate ValidLine(buffer: seq<byte>, start: nat, end: nat)
  requires start <= end < |buffer|
{
  (start == 0 || buffer[start - 1] == 10) && buffer[end] == 10
}

function ExtractLine(buffer: seq<byte>, start: nat, end: nat): seq<byte>
  requires start <= end < |buffer|
  requires ValidLine(buffer, start, end)
{
  buffer[start..end]
}
*/


ghost predicate IsLineValid(line: seq<byte>, isLastLine: bool)
{
  |line| > 0 &&
  // No byte before the last byte can ever be a newline
  (forall j :: 0 <= j < |line| - 1 ==> !IsNewLine(line[j])) &&
  // If it's not the last line, the last byte must be a newline
  (!isLastLine ==> IsNewLine(line[|line| - 1]))
}

ghost function MergeLines(lines: seq<seq<byte>>): seq<byte>  
{
  if |lines| == 0 then [] else lines[0] + MergeLines(lines[1..])
}

ghost function SumLengths(lines: seq<seq<byte>>): int
{
  if |lines| == 0 then 0 else |lines[0]| + SumLengths(lines[1..])
}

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
  ensures MergeLines(lines) == buffer
  ensures |MergeLines(lines)| == |buffer|
  ensures forall i :: 0 <= i <= |lines| - 1 ==> IsLineValid(lines[i], i == |lines| - 1)
  ensures forall i :: 0 <= i <= |lines| - 1 ==> |lines[i]| <= |buffer| //Needed for LineContainsWord(lines[i], CharSeqToByteSeq(search_word[..])); on main
{
  var i := 0;
  lines := [];
  var line := [];

  while i < |buffer|
    invariant 0 <= i <= |buffer|
    invariant MergeLines(lines) + line == buffer[..i]
    invariant forall j :: 0 <= j < |line| ==> !IsNewLine(line[j])
    invariant forall j :: 0 <= j <= |lines| - 1 ==> IsLineValid(lines[j], false)
    invariant forall k :: 0 <= k < |lines| ==> |lines[k]| <= |buffer| //Needed for ensures on line 147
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
  
  LemmaMergeLinesAppend(lines, line);
  if |line| > 0 {
    lines := lines + [line];
  }
}

method LineContainsWord(line: seq<byte>, word: seq<byte>) returns (found: bool)
  requires ValidBufferSize(|line|)
  ensures found <==> IsSubstring(word, line)
{
  var pos := Grep(word, line);
  if pos >= 0{
    found := true;
  }
  else{
    found := false;
  }
}

method PrintMatchingLines(lines: seq<seq<byte>>)
{
  var i := 0;
  while i < |lines|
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

method ReadFileIntoBuffer(filename: array<char>, ghost env:HostEnvironment) returns (ok: bool, buffer: seq<byte>)
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
  ensures ValidBufferSize(|buffer|)
  ensures ok  ==> env.ok.ok()
  ensures !ok ==> buffer == []
{
  ok := true;
  buffer := [];

  var file_exists := FileStream.FileExists(filename, env);
  if(!file_exists){
    print "File not found: " + filename[..] + "\n";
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
  
  var ok, buffer := ReadFileIntoBuffer(filename, env);
  if ! ok{
    return;
  }

  var found_position : int32;
  if position_mode{
    found_position := Grep(CharSeqToByteSeq(search_word[..]), buffer);
    if found_position  >= 0{
      print "YES: ", found_position, "\n";
    }
    else{
      print "NO\n";
    }
  }
  else{
    var lines := SplitIntoLines(buffer);
    var matching_lines : seq<seq<byte>> := [];
    var i := 0;
    while (i < |lines|)
      invariant ValidSearchWord(search_word[..])
    {
      var found_word := LineContainsWord(lines[i], CharSeqToByteSeq(search_word[..]));
      if found_word {
        matching_lines := matching_lines + [lines[i]];
      }
      i := i + 1;
    }

    PrintMatchingLines(matching_lines);
  }

}
