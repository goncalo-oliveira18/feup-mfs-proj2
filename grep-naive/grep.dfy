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
  MatchAt(word, buffer, pos) && forall i :: 0 <= i < |buffer| - |word| + 1 ==> MatchAt(word, buffer, i) ==> pos <= i
}

method Grep(word: seq<byte>, buffer: seq<byte>) returns (pos: int32)
  requires ValidBufferSize(|buffer|)
  ensures pos == -1 <==> !IsSubstring(word, buffer)
  ensures pos >= 0 <==> 0 <= pos as int <= |buffer| - |word|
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
    //invariant 0 <= i <= file_len - word_len + 1
    invariant forall index :: 0 <= index < i ==> !MatchAt(word[..], buffer, index)
  {
    var j := 0;
    var found_match := true;
    
    while(j < word_len)
      invariant 0 <= j <= word_len
      //invariant buffer[i..i+j] == word[..j]
      invariant MatchAt(word[..j], buffer, i)
    {
      if word[j] != buffer[i+j]
      {
        found_match := false;
        break;
      }
      //assert word[..j + 1][..j] == word[..j];
      j := j + 1;

    }
    
    assert found_match ==> buffer[i..i+|word|] == word[..];
    //assert !found_match ==> buffer[i..i+|word|] != word[..];
    if found_match{
      return i as int32;
    }
    
    //assert buffer[i..i+|word|] != word[..];
    //assert !MatchAt(word[..], buffer, i);
    i := i + 1;
  }

  return -1;
}

function CharSeqToByteSeq(chars: seq<char>): seq<byte>
  requires ValidSearchWord(chars)
{
  if |chars| == 0 then []
  else [chars[0] as byte] + CharSeqToByteSeq(chars[1..])
}

method ReadFileIntoBuffer(filename: array<char>, ghost env:HostEnvironment) returns (ok: bool, buffer: seq<byte>)
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
  ensures ValidBufferSize(|buffer|)
{
  ok := true;
  buffer := [];

  var file_exists := FileStream.FileExists(filename, env);
  if(!file_exists){
    print "File not found: " + filename[..] + "\n";
    return;
  }

  var target_file_exists := FileStream.FileExists(filename, env);
  if(!target_file_exists){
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
    print "Expected usage: grep.exe <word> <file>\n";
    return;
  }

  var search_word := HostConstants.GetCommandLineArg(1, env);
  var filename := HostConstants.GetCommandLineArg(2, env); 

  if !ValidSearchWord(search_word[..])
  {
    print "Invalid search word: " + search_word[..] + "\n";
    return;
  }
  
  var ok, buffer := ReadFileIntoBuffer(filename, env);
  if ! ok{
    return;
  }

  var found_position : int32 := Grep(CharSeqToByteSeq(search_word[..]), buffer);

  if found_position  >= 0{
    print "YES: ", found_position, "\n";
  }
  else{
    print "NO\n";
  }

}
