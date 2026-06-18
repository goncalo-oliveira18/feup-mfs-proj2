/*
 * This is the skeleton for your line reverse utility.
 *
 */

include "Io.dfy"



/*=========================== UTIL PREDICATES ========================= */



//Verifies that the buffer size is valid. 
//This is important to ensure that we don't exceed the maximum buffer size allowed by the system.
ghost predicate ValidBufferSize(len: int)
{
  0 <= len < 0x80000000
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



/*=========================== UTIL FUNCTIONS ========================= */


// Concatenates all lines back into a flat byte sequence
// Used as the correctness spec for SplitIntoLines: MergeLines(lines) == buffer
ghost function MergeLines(lines: seq<seq<byte>>): seq<byte>  
{
  if |lines| == 0 then [] else lines[0] + MergeLines(lines[1..])
}

// Reverses the order of the lines. Is only used to help with the verification
ghost function reverseLines(lines: seq<seq<byte>>): seq<seq<byte>>
{
  if |lines| == 0 then [] else reverseLines(lines[1..]) + [lines[0]]
}



/*========================= UTIL LEMMAS ============================*/



// Required by SplitIntoLines to prove MergeLines(lines) == buffer when appending one line at a time in the loop 
// (Necessary because MergeLines evaluates recursively from left-to-right (head), while the loop accumulates lines by appending to the right (tail)
lemma LemmaMergeLinesAppend(lines: seq<seq<byte>>, line: seq<byte>)
ensures MergeLines(lines + [line]) == MergeLines(lines) + line
{
  if |lines| == 0 {
    // Base case
    calc {
      MergeLines([] + [line]);
      ==
      MergeLines([line]);
      ==
      line;
      ==
      MergeLines([]) + line;
    }
  }else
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

// Makes sure that the lenght of the merged lines is the same before and after reversing
//This is important for the correctness of the reverse, since we need to know that the reversed lines also satisfy the buffer size requirements
lemma {:induction lines} LemmaReverseSameLengthMerged(lines: seq<seq<byte>>)
  ensures |MergeLines(lines)| == |MergeLines(reverseLines(lines))|
{
  if |lines| == 0 {
  } else {
    //induction hypothesis
    calc {
      |MergeLines(lines)|;
      ==
      |lines[0]| + |MergeLines(lines[1..])|;
      == {LemmaReverseSameLengthMerged(lines[1..]);}
      |lines[0]| + |MergeLines(reverseLines(lines[1..]))|; //by the induction hypothesis
      == {LemmaMergeLinesAppend(reverseLines(lines[1..]), lines[0]); }
      |MergeLines(reverseLines(lines[1..]) + [lines[0]])|; //by LemmaMergeLinesAppend
      == 
      |MergeLines(reverseLines(lines))|; //by the definition of reverseLines
    }
  }
}

// This lemma is used to help the verifier understand the relationship between the MergeLines of the first i lines and the MergeLines of the first i+1 lines
// It shows that appending the next line to the MergeLines of the first i lines gives us the MergeLines of the first i+1 lines, which is crucial for the correctness of the loop in MergeLinesToBuffer
lemma  MergeLinesStep(lines: seq<seq<byte>>, i: int)
  requires 0 <= i < |lines|
  ensures MergeLines(lines[..i]) + lines[i] == MergeLines(lines[..i+1])
{
  if i == 0 {
    calc {
      MergeLines(lines[..0]) + lines[0];
      ==
      [] + lines[0];
      ==
      lines[0];
      ==
      MergeLines(lines[..1]);
    }
  } else {
    // Induction hypothesis
    calc {
      MergeLines(lines[..i]) + lines[i];

      ==

      (lines[0] + MergeLines(lines[1..i])) + lines[i];

      ==

      lines[0] + (MergeLines(lines[1..i]) + lines[i]);

      == {assert (lines[1..])[..i] == lines[1..i+1]; 
          assert (lines[1..])[..(i-1)] == lines[1..i]; 
          MergeLinesStep(lines[1..], i - 1);}

      lines[0] + MergeLines(lines[1..i+1]);

      == {LemmaMergeLinesAppend(lines[1..i+1], lines[0]);} 

      //lines[0] + MergeLines(lines[1..i+1]) == MergeLines([lines[0]] + lines[1..i+1]) == MergeLines(lines[..i+1])

      MergeLines(lines[..i+1]);
    }
  }
}



/*=========================== MAIN METHODS FOR THE ALGORITHM =========================*/


method SplitIntoLines(buffer: seq<byte>) returns (lines: seq<seq<byte>>)
  requires ValidBufferSize(|buffer|)
  // MergeLines is the key correctness property: no bytes are lost or invented
  ensures MergeLines(lines) == buffer
  ensures |buffer| == 0 ==> lines == []
  // Each line is structurally valid
  ensures forall i :: 0 <= i <= |lines| - 1 ==> IsLineValid(lines[i], i == |lines| - 1)
  ensures forall i :: 0 <= i <= |lines| - 1 ==> |lines[i]| <= |buffer|

  // The total length of the merged lines must also satisfy the buffer size requirement, since it's the same as the original buffer
  //Useful for the other methods that rely on the merged lines to have the same length as the original buffer, so they can also satisfy the buffer size requirements
  ensures ValidBufferSize(|MergeLines(lines)|)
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
    //The lines built are valid
    invariant forall j :: 0 <= j <= |lines| - 1 ==> IsLineValid(lines[j], false)
    //The lines built so far are smaller than the original buffer, so they can never exceed the buffer size requirement
    invariant forall k :: 0 <= k < |lines| ==> |lines[k]| <= |buffer|

    //The merged lines so far plus the current line being built must also satisfy the buffer size requirement
    invariant ValidBufferSize(|MergeLines(lines)|)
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


method ReverseLines(lines: seq<seq<byte>>) returns (reverse_lines: seq<seq<byte>>)
  requires ValidBufferSize(|MergeLines(lines)|)
  requires forall l :: l in lines ==> ValidBufferSize(|l|)
  requires forall i :: 0 <= i <= |lines| - 1 ==> IsLineValid(lines[i], i == |lines| - 1)

  //We need to ensure that thhe reverse of the lines is correct
  ensures reverseLines(lines) == reverse_lines
  //each line has a valid structure
  ensures forall i :: 0 <= i <= |reverse_lines| - 1 ==> IsLineValid(reverse_lines[i], i == 0)
  //each line must have a valid buffer size
  ensures forall i :: 0 <= i <= |reverse_lines| -1 ==> ValidBufferSize(|reverse_lines[i]|)
  //The reverse must have the same number of lines as the original. No new line must be added
  ensures |lines| == |reverse_lines|
  //The merged reverse must have the same length as the merged original. No byte must be lost or invented
  ensures |MergeLines(lines)| == |MergeLines(reverse_lines)|
  //The reverse must be also a valid buffer size (since it's the same length as the original)
  ensures ValidBufferSize(|MergeLines(reverse_lines)|)
{
  

  reverse_lines := [];

  //No lines to reverse
  if (|lines| == 0 && |reverse_lines| == 0){
    return reverse_lines;
  }

  var line: seq<byte> := [];
  var i := |lines| - 1;
  while i >= 0
    invariant -1 <= i <= |lines| - 1
    invariant forall j :: 0 <= j <= |reverse_lines| - 1 ==> IsLineValid(reverse_lines[j], j == 0)
    invariant forall j :: 0 <= j <= |reverse_lines| - 1 ==> ValidBufferSize(|reverse_lines[j]|)
    invariant |reverse_lines| == |lines| - 1 - i
    invariant forall k :: 0 <= k < |reverse_lines| ==> reverse_lines[k] == lines[|lines| - 1 - k]
    invariant reverse_lines == reverseLines(lines[i+1..])

  {
    
    line := lines[i];
    reverse_lines := reverse_lines + [line];
    i := i - 1;
  }

  //Help the verifier understand the final state after the loop
  //The line must have the same lenght as the reverse after merged
  //Helps to validate the last postcondition
  LemmaReverseSameLengthMerged(lines);
  assert |reverse_lines| == |lines|;

}



/* =========================== METHODS FOR BUFFER MANIPULATION (used for the write operation) ========================= */



method BufferToArray(buffer: seq<byte>) returns (array_buffer: array<byte>)
  requires ValidBufferSize(|buffer|)
  // The array buffer must have the same contents as the original buffer
  ensures array_buffer[..] == buffer
  // The length of the array buffer must be the same as the original buffer
  ensures array_buffer.Length as int == |buffer|
{
  var len := |buffer|;
  
  array_buffer := new byte[len];

  //The buffer is empty, so just return the empty array
  if(len == 0){
    return array_buffer;
  }

  for i: int := 0 to len
    invariant 0 <= i <= len
    invariant array_buffer[..i] == buffer[..i]
  {
    array_buffer[i] := buffer[i];
  }
}


method MergeLinesToBuffer(lines: seq<seq<byte>>) returns (buffer: seq<byte>)
  requires ValidBufferSize(|MergeLines(lines)|)
  requires forall l :: l in lines ==> ValidBufferSize(|l|)

  //The merged lines must have the same contents as output the buffer
  ensures buffer == MergeLines(lines)
  //The buffer must have a valid buffer size (same as the merged lines)
  ensures ValidBufferSize(|buffer|)
{
  buffer := [];
  var i := 0;
  assert buffer == MergeLines(lines[..0]); //just a helpful assertion to show the initial state of the loop satisfies the invariant
  while i < |lines| 
    invariant 0 <= i <= |lines|
    //Reconstructs the exact progress of merging lines up to index i
    invariant buffer == MergeLines(lines[..i])
    invariant |buffer| == |MergeLines(lines[..i])|
  {
    MergeLinesStep(lines, i);
    buffer := buffer + lines[i];
    i := i + 1;
  }

  //Help the verifier understand the final state after the loop
  assert i == |lines|;
  assert lines[..i] == lines;
  assert buffer == MergeLines(lines);
}



/*=========================== METHODS FOR IO =========================*/


//Reads a file into a buffer. Returns false if the file doesn't exist or if there was an error reading the file, true otherwise. On failure, the buffer is empty.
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

  // Check if the file exists before trying to read it
  var file_exists := FileStream.FileExists(filename, env);
  if(!file_exists){
    print "File not found: " + filename[..] + "\n";
    ok := false;
    return;
  }

  // Get the file length to know how much to read
  var file_length_ok, target_file_len := FileStream.FileLength(filename, env);
  if(!file_length_ok){
    print "Couldn't get file length: " + filename[..] + "\n";
    ok := false;
    return;
  }

  // Open the file for reading
  var open_ok, filestream := FileStream.Open(filename, env);
  if(!open_ok){
    print "Failed to open file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  // Read the file contents into an array buffer, which is then converted into a sequence buffer
  var array_buffer := new byte[target_file_len];
  var read_ok := filestream.Read(0, array_buffer, 0, target_file_len);
  if(!read_ok){
    print "Failed to read file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  buffer := array_buffer[..];
}


//Writes a sequence of lines to a file. Returns false if there was an error writing to the file, true otherwise. On failure, the file is not modified.
method WriteLinesToFile(lines: seq<seq<byte>>, filename: array<char>, ghost env: HostEnvironment) returns (ok: bool)
  requires ValidBufferSize(|MergeLines(lines)|) //the content to write must satisfy the buffer size requirement
  requires forall l :: l in lines ==> ValidBufferSize(|l|) //each line must satisfy the buffer size requirement
  requires env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
  ensures ok ==> env.ok.ok()
{
  ok := true;

  // If there are no lines to write, we can just return without modifying the file
  if |lines| == 0 {
    print "No lines to write\n";
    return;
  }

  //Opens the file for writing
  var open_ok, filestream := FileStream.Open(filename, env);
  if(!open_ok){
    print "Failed to open file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  //Merge the lines into a single buffer and convert it to an array for writing
  var buffer := MergeLinesToBuffer(lines);
  var buffer_array := BufferToArray(buffer);

  var file_length := buffer_array.Length as int32;
  
  //Write the buffer to the file
  var write_ok := filestream.Write(0, buffer_array, 0, file_length);
  if(!write_ok){
    print "Failed to write to file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  //Close the file after writing
  var close_ok := filestream.Close();
  if(!close_ok){
    print "Failed to close file: " + filename[..] + "\n";
    ok := false;
    return;
  }

  return ;
}


/*=========================== MAIN METHOD =========================*/


method {:main} Main(ghost env: HostEnvironment?)
  requires env != null && env.Valid() && env.ok.ok()
  modifies env.ok
  modifies env.files
{

  //Get the number of command line arguments
  var numb_args := HostConstants.NumCommandLineArgs(env);
  if (numb_args < 3){
    print "Usage: reverse <input file> <output file>\n";
    return;
  }


  //get the input and output file names from the command line arguments
  var input_file := HostConstants.GetCommandLineArg(1, env);
  var output_file := HostConstants.GetCommandLineArg(2, env);

  //chek if both file exist
  var input_exists := FileStream.FileExists(input_file, env);
  var output_exists := FileStream.FileExists(output_file, env);
  if (!input_exists){
    print "Input file does not exist\n";
    return;
  }
  if (output_exists){
    print "Output file already exists\n";
    return;
  }

  //read the input file into a buffer
  var buffer_ok, buffer := ReadFileIntoBuffer(input_file, env);
  if (!buffer_ok){
    print "Failed to read input file\n";
    return;
  }


  //Separate the file into lines
  var lines := SplitIntoLines(buffer);

  //Reverse the lines
  var reverse_lines := ReverseLines(lines);

  //Write the reversed lines to the output file
  var write_ok := WriteLinesToFile(reverse_lines, output_file, env);
  if (!write_ok){
    print "Failed to write to output file\n";
    return;
  }
    print "Reversed file written successfully\n";
}
