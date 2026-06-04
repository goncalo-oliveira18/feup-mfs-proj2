/*  
 * This is the skeleton for the grep utility.
 * In this folder you should include a grep utility based
 * on the "naive" string matching algorithm.
 *
 */

include "Io.dfy"

method min(x: int, y: int) returns(result: int)
ensures result <= x && result <= y
ensures result == x || result == y
{
  if x < y{
    result := x;
  }
  else{
    result := y;
  }
}
predicate no_match_at(buffer: seq<byte>, word: seq<byte>, pos: nat)
{
    pos + |word| > |buffer| || buffer[pos..pos+|word|] != word[..]
}

function CharSeqToByteSeq(chars: seq<char>): seq<byte>
requires forall i :: 0 <= i < |chars| ==> chars[i] as int < 256
{
  if |chars| == 0 then []
  else [chars[0] as byte] + CharSeqToByteSeq(chars[1..])
}
predicate  match_at<T(==)>(t: seq<T>, p:seq<T>, pos:nat)
    requires 0 <= pos < |t|
{
    pos + |p| <= |t| && p == t[pos..pos+|p|]
}

ghost predicate IsSubstring(sub: seq<byte>, full: seq<byte>) {
    exists i :: 0 <= i < |full| && match_at(full, sub, i)
}

method grep(search_word: seq<byte>, buffer: array<byte>) returns (found_position: int32)
requires forall i :: 0 <= i < |search_word| ==> search_word[i] as int < 256
requires 0 <= buffer.Length < 0x80000000
ensures found_position == -1 ==> forall index :: 0 <= index < buffer.Length - |search_word| + 1 ==> no_match_at(buffer[..], search_word[..], index)
ensures found_position >= 0 ==> 0 <= found_position as int <= buffer.Length - |search_word|
ensures found_position >= 0 ==> buffer[found_position..found_position as int + |search_word|] == search_word[..]
{
  var i := 0;
  var file_len := buffer.Length;
  var word_len  := |search_word|;

  if(file_len < word_len){
    return -1;
  }

  while(i <= file_len - word_len)
  invariant 0 <= i <= file_len - word_len + 1
  invariant forall index :: 0 <= index < i ==> no_match_at(buffer[..], search_word[..], index)
  {
    var j := 0;
    var found_match := true;
    while(j < word_len)
    invariant 0 <= j <= word_len
    invariant buffer[i..i+j] == search_word[..j]
    {
      if search_word[j] as byte != buffer[i+j]
      {
        found_match := false;
        break;
      }
      assert search_word[..j + 1][..j] == search_word[..j];
      j := j + 1;

    }
    assert found_match ==> buffer[i..i+|search_word|] == search_word[..];
    assert !found_match ==> buffer[i..i+|search_word|] != search_word[..];
    if found_match{
     
      return i as int32;
    }
    assert buffer[i..i+|search_word|] != search_word[..];
    assert no_match_at(buffer[..], search_word[..], i);
    i := i + 1;
  }
return -1;
}

method {:main} Main(ghost env:HostEnvironment)
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
{
  print "TODO!\n"; 
  var num_args := HostConstants.NumCommandLineArgs(env);

  if num_args < 3 {
    print "Expected usage: grep.exe <word> <file>\n";
    return;
  }
  var a := [1, 2, 3];

  var search_word := HostConstants.GetCommandLineArg(1, env);
  var target_file := HostConstants.GetCommandLineArg(2, env); 

  if !(forall i :: 0 <= i < search_word.Length ==> search_word[i] as int < 256)
  {
    print "Invalid search word: " + search_word[..] + "\n";
    return;
  }
  var target_file_exists := FileStream.FileExists(target_file, env);
  if(!target_file_exists){
    print "File not found: " + target_file[..] + "\n";
    return;
  }
  assert env.Valid();
  var file_length_ok, target_file_len := FileStream.FileLength(target_file, env);
  if(!file_length_ok){
    print "Couldn't get file length: " + target_file[..] + "\n";
    return;
  }

  var open_ok, filestream := FileStream.Open(target_file, env);
  if(!open_ok){
    print "Failed to open file: " + target_file[..] + "\n";
    return;
  }

  var buffer := new byte[target_file_len];
  
  var read_ok := filestream.Read(0, buffer, 0, target_file_len);
  if(!read_ok){
    print "Failed to read file: " + target_file[..] + "\n";
    return;
  }
  var found_position : int32 := grep(CharSeqToByteSeq(search_word[..]), buffer);

  if found_position  >= 0{
    print "YES: ", found_position, "\n";
  }
  else{
    print "NO\n";
  }
}
