/*  
 * This is the skeleton for the grep utility.
 * In this folder you should include a grep utility based
 * on the Knuth-Morris-Pratt algorithm.
 *
 */

include "Io.dfy"

predicate IsProperPrefixSuffix(P: seq<byte>, q: nat, k:nat)
requires q <|P|
{
  // Pk ⊏ Pq+1 (Pk must be a proper prefix/suffix, so length k < q + 1)
  k <= q &&
  // Prefix must match the suffix (both with size k)
  P[..k] == P[q + 1 - k .. q + 1]
}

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

// True when word appears in buffer starting exactly at pos
ghost predicate MatchAt(word: seq<byte>, buffer: seq<byte>, pos: nat)
{
    pos + |word| <= |buffer| && word == buffer[pos .. pos + |word|]
}

ghost predicate IsOrdered(sequence: seq<nat>)
{
  forall i, j :: 0 <= i < j < |sequence| ==> sequence[i] < sequence[j] 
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

method {:main} Main(ghost env:HostEnvironment?)
  requires env != null && env.Valid() && env.ok.ok()
{
  print "TODO!\n";  
}