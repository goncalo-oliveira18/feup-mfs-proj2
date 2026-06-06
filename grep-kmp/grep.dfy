/*  
 * This is the skeleton for the grep utility.
 * In this folder you should include a grep utility based
 * on the Knuth-Morris-Pratt algorithm.
 *
 */

include "Io.dfy"
include "grep-kmp-utils.dfy"

// True when k is the length of a proper prefix of P[..q+1] that is also a suffix.
// "Proper" means k < q+1, i.e. the prefix/suffix is strictly shorter than the
// full substring, so k == 0 (empty) is always valid.
predicate IsProperPrefixSuffix(P: seq<byte>, q: nat, k:nat)
requires q <|P|
{
  // Pk ⊏ Pq+1 (Pk must be a proper prefix/suffix, so length k < q + 1)
  k <= q &&
  // Prefix must match the suffix (both with size k)
  P[..k] == P[q + 1 - k .. q + 1]
}

// True when k is the longest such proper prefix-suffix for P[..q+1].
// Used as the specification for what π[q] must equal.
predicate IsMaxProperPrefixSuffix(P: seq<byte>, q: nat, k: nat)
  requires q < |P|
{
  IsProperPrefixSuffix(P, q, k) &&
  forall alternative :: k < alternative <= q ==> !IsProperPrefixSuffix(P, q, alternative)
}


// Corresponds to Lemma 32.5 (CLRS), the Prefix-Function Iteration Lemma.
// Property: The proper prefix-suffix relation is nested/transitive.
// Formally: If 'alt' and 'k' are both valid prefix-suffixes of P[..q],
//           then 'alt' must also be a valid prefix-suffix of the smaller prefix P[..k-1].
//
// Example (P = "abaab"):
//   Let q = 4       -> P[..5]   = "abaab"
//   Let k = 2       -> P[..2]   = "ab"   (Valid suffix: P[3..5] = "ab")
//   Let alt = 1     -> P[..1]   = "a"    (Valid suffix: P[4..5] = "a")
//   Conclusion      -> "a" must be a valid prefix-suffix of "ab" (which is P[..k])
lemma Lemma32_5(P: seq<byte>, q: nat, k: nat, alt: nat)
  requires q < |P|
  requires k <= q
  requires alt < k
  requires IsProperPrefixSuffix(P, q, k)
  requires IsProperPrefixSuffix(P, q, alt)
  ensures IsProperPrefixSuffix(P, k - 1, alt)
{
  /* Dafny proves this automatically, just kept to serve as an explicit proof
  calc{
    P[..alt];
    ==
    P[q + 1 - alt .. q + 1];
    ==
    P[q + 1 - k .. q + 1][k - alt .. k];
    ==
    P[k - alt .. k];
  }
  */
}

// Corresponds to Lemma 32.6 (CLRS): Dropping last character match.
// Property: A match of length k ending at q implies a match of length k-1 ending at q-1.
// Formally: If P[..k] == P[q + 1 - k .. q + 1], then dropping the last byte from 
//           both slices preserves the equality for the remaining prefix-suffix.
//
// Example (P = "abaab"):
//   Let q = 4, k = 2 -> P[..2]  = "ab"   and P[3..5] = "ab"  (They match!)
//   Drop last char   -> P[..1]  = "a"    and P[3..4] = "a"   (They still match at q-1!)
//   Final character  -> P[k-1]  = P[1] = 'b' | P[q] = P[4] = 'b' (Characters match!)
lemma Lemma32_6(P: seq<byte>, q: nat, k: nat)
  requires q < |P|
  requires 0 < k <= q
  requires IsProperPrefixSuffix(P, q, k)
  ensures IsProperPrefixSuffix(P, q - 1, k - 1)
  ensures P[k - 1] == P[q]
{
  /* Dafny proves this automatically, just kept to show explicitly what it proves
  // Prove the character match at the split point
  assert P[..k][k - 1] == P[q + 1 - k .. q + 1][k - 1];
  
  // Prove the remaining prefix-suffix match by dropping that last character
  assert P[..k - 1] == P[q + 1 - k .. q];
  */
}

// Computes the prefix function π for pattern P (CLRS COMPUTE-PREFIX-FUNCTION)
// π[q] is the length of the longest proper prefix of P[..q+1] that is also a suffix
method ComputePrefixFunction(P: seq<byte>) returns (pi: seq<nat>)
requires |P| >= 1
ensures |pi| == |P|
ensures forall q :: 1 <= q < |P| ==> IsMaxProperPrefixSuffix(P, q, pi[q])
ensures forall x :: 0 <= x < |pi| ==> pi[x] <= x
ensures forall x :: 1 <= x < |pi| ==> pi[x] <= pi[x-1] + 1
{
  var m := |P|;
  var pi_array := new nat[m](i => 0);
  pi_array[0] := 0;
  var k : nat := 0;

  for q := 1 to m
    // A proper suffix length can never exceed the length of the substring it belongs to
    invariant forall x :: 0 <= x < q ==> pi_array[x] <= x
    // At the start of step q, the current match length k is inherited from the previous slot
    invariant q > 1 ==> k == pi_array[q - 1]
    // Throughout the fallback loop, k is bounded by the maximum match from the previous iteration
    invariant 0 <= k <= pi_array[q - 1]
    // Adding one new character can grow the maximum match length by at most 1
    invariant forall x :: 1 <= x < q ==> pi_array[x] <= pi_array[x-1] + 1
    // Every completed slot 'i' in the history array holds a valid, proper prefix-suffix length
    invariant forall i :: 1 <= i < q ==> IsMaxProperPrefixSuffix(P, i, pi_array[i])
    // At the start of each iteration of the for loop, we have k = π[q-1]
    invariant IsProperPrefixSuffix(P, q - 1, k)
    
  {
    // Fall back through π*(q-1) until we find a match or exhaust all candidates
    // Lemma 32.5 guarantees no valid candidate is skipped during fallback
    while k > 0 && P[k] != P[q]
      invariant IsProperPrefixSuffix(P, q - 1, k)
      // All candidates longer than k have already been ruled out
      invariant forall alt :: k < alt <= q ==> IsProperPrefixSuffix(P, q - 1, alt) ==> P[alt] != P[q]
      invariant forall i :: 1 <= i < q ==> IsMaxProperPrefixSuffix(P, i, pi_array[i])
      decreases k // Strict decrease guaranteed because pi_array[k-1] <= k-1 < k
    {

      // Proves no valid prefix-suffix exists in the gap between the current k and pi_array[k-1].
      // This guarantees that pi_array[k-1] is the absolute next largest valid candidate.
      forall alt {:trigger IsProperPrefixSuffix(P, q - 1, alt)} | pi_array[k - 1] < alt < k
        ensures !IsProperPrefixSuffix(P, q - 1, alt)
      {
        if IsProperPrefixSuffix(P, q - 1, alt) {
          Lemma32_5(P, q - 1, k, alt); // Says IsProperPrefixSuffix(P, k - 1, alt)
          assert false; // Contradiction: IsMaxProperPrefixSuffix(P, k - 1, pi_array[k - 1]) ==> (expanding def.) ==> !IsProperPrefixSuffix(P, k - 1, alt)
        }
      }

      // Functional iteration down the chain of valid proper prefix-suffix lengths:
      // π*[q-1] = { π[q-1], π⁽²⁾[q-1], π⁽³⁾[q-1], ... }
      k := pi_array[k - 1];
    }

    var k_before := k;
    if P[k] == P[q] {
      assert P[..k_before] == P[q - k_before .. q];
      assert P[..k_before + 1] == P[q - k_before .. q + 1];
      k := k_before + 1;
    } else {
      k := 0;
    }

    // Corollary 32.7: k is maximal: no longer match exists for P[..q+1].
    forall alt | k < alt <= q
      ensures !IsProperPrefixSuffix(P, q, alt)
    {
      if IsProperPrefixSuffix(P, q, alt) {
        Lemma32_6(P, q, alt); // Says IsProperPrefixSuffix(P, q - 1, alt - 1) && P[alt - 1] == P[q]
        assert false; // Contradiction: While loop invariant says forall alt :: k < alt <= q ==> IsProperPrefixSuffix(P, q - 1, alt) ==> P[alt] != P[q]
      }
    }

    pi_array[q] := k;
  }

  return pi_array[..];
}

// Searches for all occurrences of pattern P in text T using the KMP algorithm.
// Returns the starting positions of all matches in order (CLRS KMP-MATCHER).
method KMPMatcher(T: seq<byte>, P: seq<byte>) returns (shifts: seq<nat>)
  requires |P| >= 1 && |T| >= 0
  ensures IsOrdered(shifts)
  ensures forall x :: 0 <= x < |shifts| ==> MatchAt(P, T, shifts[x])
{
  var n := |T|;
  var m := |P|;
  var pi : seq<nat> := ComputePrefixFunction(P);
  var q := 0; // Number of characters matched so far
  shifts := [];

  for i := 0 to n
  invariant 0 <= q < m
  // q characters have been matched, so q cannot exceed i
  invariant q <= i
  invariant IsOrdered(shifts)
  // Every recorded shift ends before the current position
  invariant |shifts| > 0 ==> shifts[|shifts| - 1] <= i - m
  // Every recorded shift is a valid match
  invariant forall x :: 0 <= x < |shifts| ==> MatchAt(P, T, shifts[x])
  // The prefix of P of length q perfectly matches the text slice ending at i
  invariant P[..q] == T[i - q .. i]
  {
    // Fall back through π*(q) until we find a character match or exhaust candidates
    // (CLRS lines 6-7: simulates automaton state transitions via the prefix function)
    while q > 0 && P[q] != T[i]
      invariant 0 <= q
      decreases q
      invariant P[..q] == T[i - q .. i]
    {
      q := pi[q - 1];
    }

    // Extend the match by one character if possible (CLRS line 8-9)
    assert P[q] == T[i] ==> P[..q + 1] == T[i - q .. i + 1];
    if P[q] == T[i] {
      q := q + 1;
    }

    // A full match has been found: record the shift and reset via π (CLRS lines 10-12)
    if q == m {
      shifts := shifts + [i - m + 1];
      q := pi[q - 1]; 
    }
    
  }
  return shifts;
}

// Returns the position of the first occurrence of word in buffer,
// or -1 if no match exists. Used with the -p flag.
method GrepKMP(word: seq<byte>, buffer: seq<byte>) returns (pos: int32)
  requires ValidBufferSize(|buffer|)
  ensures pos >= 0 ==> MatchAt(word, buffer, pos as nat)
  // KMPMatcher still missing completeness (ensure that all matches are in shifts)
  //ensures pos < 0 <==> !IsSubstring(word, buffer)
  //ensures pos >= 0 ==> IsFirstOccurence(word, buffer, pos as nat)
{
  if |word| == 0 {
    return 0;
  }
  var shifts := KMPMatcher(buffer, word);
  if |shifts| == 0 {
    return -1;
  }
  return shifts[0] as int32;
}

// Splits buffer into lines and records the buffer offset at which each line begins.
// This is the key pre-processing step that lets GrepLinesKMP map a KMP shift
// position (an index into buffer) back to the containing line without rescanning every line
method SplitIntoLinesWithOffsets(buffer: seq<byte>) returns (lines: seq<seq<byte>>, offsets: seq<nat>)
  // MergeLines is the key correctness property: no bytes are lost or invented
  ensures MergeLines(lines) == buffer
  ensures |buffer| == 0 ==> lines == [] && offsets == []
  ensures |lines| == |offsets|
  // Every line ends with '\n', except possibly the last (EOF line)
  ensures forall i :: 0 <= i < |lines| ==> IsLineValid(lines[i], i == |lines| - 1)
   // Each line fits within the buffer
  ensures forall i :: 0 <= i < |lines| ==> |lines[i]| <= |buffer|
  // Each offset is in bounds: the line slice fits within the buffer
  ensures forall i :: 0 <= i < |offsets| ==> offsets[i] + |lines[i]| <= |buffer|
  // Each line is exactly the buffer slice starting at its offset
  ensures forall i :: 0 <= i < |offsets| ==> buffer[offsets[i]..offsets[i] + |lines[i]|] == lines[i]
  // Offsets are strictly increasing: lines appear in order and never overlap
  ensures IsOrdered(offsets)
{
  var i := 0;
  lines := [];
  offsets := [];
  var line := [];
  var line_start := 0;

  while i < |buffer|
    invariant 0 <= i <= |buffer|
    invariant |lines| == |offsets|
    // Completed lines plus the current partial line reconstruct the buffer up to i
    invariant MergeLines(lines) + line == buffer[..i]
    // Current line being built has no newline yet
    invariant forall j :: 0 <= j < |line| ==> !IsNewLine(line[j])
    invariant forall j :: 0 <= j <= |lines| - 1 ==> IsLineValid(lines[j], false)
    invariant forall j :: 0 <= j < |lines| ==> |lines[j]| <= |buffer|
    // line_start tracks where the current partial line began in buffer
    invariant line_start + |line| == i
    invariant forall j :: 0 <= j < |offsets| ==> offsets[j] + |lines[j]| <= |buffer|
    invariant forall j :: 0 <= j < |offsets| ==> buffer[offsets[j]..offsets[j] + |lines[j]|] == lines[j]
    // All recorded offsets lie strictly before line_start, enabling the monotonicity proof on append
    invariant forall j :: 0 <= j < |offsets| ==> offsets[j] < line_start
    invariant forall i, j :: 0 <= i < j < |offsets| ==> offsets[i] < offsets[j]
  {
    line := line + [buffer[i]];
    if IsNewLine(buffer[i])
    {
      LemmaMergeLinesAppend(lines, line);
      lines := lines + [line];
      offsets := offsets + [line_start];
      line_start := i + 1;
      line := [];
    }
    i := i + 1;
  }
  // Handle last line which may not end with \n (EOF)
  LemmaMergeLinesAppend(lines, line);
  if |line| > 0 {
    lines := lines + [line];
    offsets := offsets + [line_start];
  }
}

// Multi-line grep (Unix grep mode)
// Finds matching lines by running KMP once on the text buffer and 
// mapping the global shift positions back to line indices using precomputed offsets
// Matches spanning across multiple lines are dynamically skipped
method GrepLinesKMP(word: seq<byte>, buffer: seq<byte>, lines: seq<seq<byte>>, offsets: seq<nat>)returns (matching_lines: seq<seq<byte>>, ghost matching_indices: seq<nat>)
  requires MergeLines(lines) == buffer
  requires ValidBufferSize(|buffer|)
  requires |lines| == |offsets|
  requires IsOrdered(offsets)
  requires forall i :: 0 <= i < |offsets| ==> offsets[i] + |lines[i]| <= |buffer|
  requires forall i :: 0 <= i < |offsets| ==> buffer[offsets[i]..offsets[i] + |lines[i]|] == lines[i]
  // Correctness: Every output line structurally contains the target pattern
  ensures forall i :: 0 <= i < |matching_lines| ==> IsSubstring(word, matching_lines[i])
  // Order preservation
  ensures forall i, j :: 0 <= i < j < |matching_indices| ==> matching_indices[i] < matching_indices[j]
  ensures |matching_lines| == |matching_indices|
  ensures forall i :: 0 <= i < |matching_indices| ==> matching_indices[i] < |lines|
  ensures forall i :: 0 <= i < |matching_lines| ==> matching_lines[i] == lines[matching_indices[i]]
{
  matching_lines := [];
  matching_indices := [];
  if |word| == 0 {
    matching_lines := lines;
    matching_indices := seq(|lines|, i requires 0 <= i < |lines| => i);
    assert forall i :: 0 <= i < |lines| ==> MatchAt(word, lines[i], 0);
    return;
  }
  var shifts := KMPMatcher(buffer, word);
  assert IsOrdered(shifts);

  var si := 0;
  var li := 0;
  var lastAdded: int := -1; // Tracker for deduplication of lines

  while si < |shifts|
    invariant 0 <= li <= |lines|
    invariant |matching_lines| == |matching_indices|
    invariant forall j :: 0 <= j < |matching_indices| ==> matching_indices[j] < |lines|
    // Progress boundaries: Ensures li only advances forward
    invariant |matching_indices| > 0 ==> matching_indices[|matching_indices| - 1] <= li
    invariant forall j, k :: 0 <= j < k < |matching_indices| ==> matching_indices[j] < matching_indices[k]
    // Deduplication link: Connects runtime 'lastAdded' to ghost 'matching_indices'
    invariant lastAdded == -1 <==> |matching_indices| == 0
    invariant lastAdded != -1 ==> matching_indices[|matching_indices| - 1] == lastAdded as nat
    // Strong invariant: word is fully contained in each matched line
    invariant forall j :: 0 <= j < |matching_lines| ==> IsSubstring(word, matching_lines[j])
    invariant forall j :: 0 <= j < |matching_lines| ==> matching_lines[j] == lines[matching_indices[j]]
    decreases |shifts| - si
  {
    var s := shifts[si];

    // Catch up line index 'li' to the current buffer match position 's'
    while li < |lines| && offsets[li] + |lines[li]| <= s
      invariant 0 <= li <= |lines|
      decreases |lines| - li
    {
      li := li + 1;
    }
    
    // Only add if word fits entirely within line li (no cross-boundary matches)
    if li < |lines| && offsets[li] <= s && s + |word| <= offsets[li] + |lines[li]| {
      if lastAdded != li {
        assert forall k :: 0 <= k < |word| ==> lines[li][s - offsets[li] + k] == word[k];
        assert MatchAt(word, lines[li], s - offsets[li]);
        matching_lines := matching_lines + [lines[li]];
        matching_indices := matching_indices + [li];
        lastAdded := li as int;
      }
    }
    si := si + 1;
  }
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
    var found_position := GrepKMP(word_bytes, buffer);
    if found_position  >= 0{
      print "YES: ", found_position, "\n";
    }
    else{
      print "NO\n";
    }
  }
  else{
    var lines, offsets := SplitIntoLinesWithOffsets(buffer);
    // matching_indices is ghost (discarded at runtime, used only for verification)
    var matching_lines, _ := GrepLinesKMP(word_bytes, buffer, lines, offsets);
    PrintMatchingLines(matching_lines);
  }

}
