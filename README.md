# MFS Project 2

## Group Elements

| Group Member | Student Number |
| --- | --- |
| Lucas Nelson Pinheiro Faria | 202207540 |
| Pedro Gonçalo Mendes Alves de Oliveira | 202208345 |
| Vítor Manuel Pereira Pires | 202207301 |

## Table of Contents

- [MFS Project 2](#mfs-project-2)
  - [Group Elements](#group-elements)
  - [Table of Contents](#table-of-contents)
  - [Introduction](#introduction)
  - [Accomplished Work](#accomplished-work)
    - [File Reverse Utility](#file-reverse-utility)
      - [Algorithm](#algorithm)
      - [Verification of ReverseLines](#verification-of-reverselines)
      - [Verification of MergeLinesToBuffer](#verification-of-mergelinestobuffer)
    - [Grep Naive](#grep-naive)
      - [Algorithm](#algorithm-1)
      - [Position Mode (-p flag)](#position-mode--p-flag)
      - [Unix Line Mode (default)](#unix-line-mode-default)
      - [Verification of GrepLines](#verification-of-greplines)
    - [Grep KMP](#grep-kmp)
      - [Algorithm](#algorithm-2)
      - [Design Decision: KMPMatcher Returns All Matches](#design-decision-kmpmatcher-returns-all-matches)
      - [Design Decision: Skipping Cross-Boundary Matches](#design-decision-skipping-cross-boundary-matches)
      - [Design Decision: lastAdded for Deduplication](#design-decision-lastadded-for-deduplication)
      - [Position Mode (-p flag)](#position-mode--p-flag-1)
      - [Unix Line Mode (default): Single-Pass Architecture](#unix-line-mode-default-single-pass-architecture)
      - [Verification of ComputePrefixFunction](#verification-of-computeprefixfunction)
      - [Verification of KMPMatcher](#verification-of-kmpmatcher)
      - [Verification of GrepLinesKMP](#verification-of-greplineskmp)
  - [Conclusion](#conclusion)
  - [References](#references)

## Introduction

This report describes the design and implementation of two verified file-manipulation utilities written in **Dafny**: a **line-reverse utility** (`reverse.dfy`) and a **grep utility** (`grep.dfy`). Both programs rely on the I/O extension provided by `Io.dfy` / `IoNative.cs` to interact with the file system and command-line arguments. The grep utility is implemented twice: once using the naive quadratic algorithm and once using the Knuth-Morris-Pratt (KMP) algorithm. All implementations are formally verified in Dafny.

## Accomplished Work

### File Reverse Utility

#### Algorithm

The reverse algorithm begins by splitting the file contents into individual lines using the `SplitIntoLines` method. Once the input is decomposed into a sequence of lines, the algorithm traverses this sequence from the last element to the first, constructing a new sequence in reversed order through the `ReverseLines` method. After the reversal, the lines are merged back into a contiguous byte buffer using the `MergeLinesToBuffer` method, followed by a conversion to an array via `BufferToArray`. Finally, the resulting buffer is written to the output file.

The overall time complexity is O(n), where n is the size of the input buffer.

**Importantly, the algorithm preserves the exact number of bytes from the original file.  
If the final line of the input does not end with an EOF or EOL byte, the algorithm intentionally does not insert one. This ensures that the reversed output contains exactly the same number of bytes as the original buffer.**

#### Verification of ReverseLines

In the end, we must guarantee four properties:

1. the sequence of lines is correctly reversed,
2. each line individually has a valid buffer size,
3. each line satisfies the predicate `IsLineValid`, that verifies that a line has a correct format, and
4. the merged buffer obtained from the reversed lines still has a valid buffer size.

To establish that the output truly corresponds to the reversal of the input, we rely on the ghost function `reverseLines`, which provides a mathematical specification of what it means to reverse a sequence of lines. This function is never executed at runtime; it is only used to help the verifier relate the implementation to the intended behavior.

The lemma `LemmaReverseSameLengthMerged` plays a crucial role in the proof. It states that merging the original lines and merging the reversed lines produce buffers of equal length. This property is essential because `ValidBufferSize` depends on the size of the merged buffer. Once we know that reversing the lines does not change the total number of bytes, we can conclude that the merged reversed lines also satisfy `ValidBufferSize`, since the original merged buffer was already known to be valid. This lemma allows the verifier to conclude that no bytes are lost or added during the reversal.

#### Verification of MergeLinesToBuffer

For the merging step, we rely on both a ghost function and a supporting lemma to make the verification succeed. The ghost function `MergeLines` provides the mathematical specification of how all lines should be concatenated into a single buffer, allowing the verifier to check that the final result truly corresponds to the merged contents of the input. However, Dafny cannot directly infer that appending one more line to the current buffer is equivalent to merging one additional line in the specification. This is where the lemma `MergeLinesStep` becomes essential: it establishes the algebraic property that `MergeLines(lines[..i]) + lines[i]` is equal to `MergeLines(lines[..i+1])`. With this lemma, the verifier can understand that each time the loop performs `buffer := buffer + lines[i]`, the invariant `buffer == MergeLines(lines[..i])` is preserved and naturally evolves into `buffer == MergeLines(lines[..i+1])`. As a result, the verifier can conclude at the end of the loop that the buffer contains exactly the merged contents of all lines, with no bytes lost or added.


### Grep Naive

#### Algorithm

The naive string matching algorithm slides a window of size `|word|` over the buffer, checking for a match at each position. For each position `i`, it compares the word byte by byte against the buffer. If any byte mismatches, it advances to position `i+1`. Time complexity is O(n×m) where n is the buffer size and m is the word length.

#### Position Mode (-p flag)

The core `Grep` method searches a `seq<byte>` buffer for a `seq<byte>` word, returning the position of the first occurrence or -1 if not found.

Both the word and buffer are represented as `seq<byte>` rather than `array<byte>`: sequences allow clean slicing in specifications (e.g. `buffer[pos..pos+|word|]`), and the word is immutable so there is no need for an array. The buffer comes from a file read, so it is converted from `array<byte>` to `seq<byte>` once in `ReadFileIntoBuffer` for uniform handling throughout.

The specification is built around three ghost predicates: `MatchAt`, `IsSubstring`, and `IsFirstOccurrence`. `Grep` is specified using `IsFirstOccurrence`, which is stronger than simply returning any match, as it guarantees the leftmost occurrence is returned.

#### Unix Line Mode (default)

By default, the program mimics Unix grep: it prints all lines containing the word rather than a position. This is toggled via the `-p` flag which switches to position mode.

The buffer is split into lines by `SplitIntoLines`. Each line includes its terminating `\n` byte. This design decision is intentional: it allows `MergeLines(lines) == buffer` to hold as the key correctness property of the split, formally guaranteeing no bytes are lost or invented. The last line is the exception, as it may or may not end with `\n` (EOF), handled explicitly after the loop.

`LineContainsWord` is a thin wrapper that passes each line as a buffer to `Grep`, reusing the verified naive algorithm directly. `GrepLines` then iterates over all lines, collecting those where `LineContainsWord` returns true.

#### Verification of GrepLines

`GrepLines` uses a ghost sequence `matching_indices` to formally specify order preservation. Line content alone cannot distinguish duplicate lines, so indices are necessary to prove the result preserves the original ordering of the input.


### Grep KMP

#### Algorithm

The Knuth-Morris-Pratt algorithm avoids redundant comparisons by precomputing a prefix function π for the pattern. When a mismatch occurs at position q in the pattern, instead of restarting from scratch, the algorithm jumps to π[q-1], the length of the longest proper prefix of the pattern that is also a suffix of the matched portion. This guarantees each character of the text is examined at most twice, giving O(n + m) time complexity versus the naive O(n × m).

<div align="center">
    <img src="assets/kmp.svg" width="800">
    <p><b>Figure 1:</b> KMP algorithm. </p>
</div>

The implementation follows CLRS Chapter 32 closely. `ComputePrefixFunction` computes π and `KMPMatcher` uses π to search the text, returning all match positions.

#### Design Decision: KMPMatcher Returns All Matches

Unlike the naive `Grep` which returns only the first occurrence, `KMPMatcher` returns all match positions as a `seq<nat>`. This matches the CLRS presentation and makes the line-mode implementation more efficient: a single call to `KMPMatcher` on the full buffer suffices for all lines, rather than one call per line.

#### Design Decision: Skipping Cross-Boundary Matches

A match at buffer position s spanning lines li and li+1 (i.e. `s + |word| > offsets[li] + |lines[li]|`) is intentionally skipped. This design choice allows the strong `IsSubstring` postcondition to be maintained: every returned line is formally verified to fully contain the word. Supporting cross-boundary matches would require a weaker specification where the word merely starts in the returned line, complicating both the postcondition and the loop invariants without meaningful gain for the common use case where search patterns do not contain newlines.

#### Design Decision: lastAdded for Deduplication

When a word appears multiple times in the same line, `KMPMatcher` produces multiple shifts that all map to the same line index. To avoid duplicate output lines, a plain runtime variable `lastAdded: int` (initialised to -1) tracks the last line index appended. This avoids querying the ghost sequence `matching_indices` in a runtime conditional, which Dafny would reject. The connection between `lastAdded` and `matching_indices` is maintained as a loop invariant for verification purposes.

#### Position Mode (-p flag)

`GrepKMP` wraps `KMPMatcher` and returns only the first shift, matching the naive `Grep` interface. Because `KMPMatcher` is both complete and returns shifts in order, `shifts[0]` is guaranteed to be the earliest match - proved via `LemmaFirstIsMin` - allowing `GrepKMP` to achieve the full `IsFirstOccurrence` postcondition.

#### Unix Line Mode (default): Single-Pass Architecture

The key architectural difference from the naive version is that the buffer is split into lines with offsets (`SplitIntoLinesWithOffsets`) rather than just lines. Each offset records the byte position in the buffer where that line begins. This allows `GrepLinesKMP` to run `KMPMatcher` once on the full buffer and then map each shift position back to its containing line in a single coordinated pass, without rescanning any line.

The naive version runs one full call to `LineContainsWord` (which itself runs `Grep`) per line. The KMP version runs `KMPMatcher` once in O(n + m) and then does a single O(|shifts| + |lines|) pass to assign shifts to lines.

#### Verification of ComputePrefixFunction

`ComputePrefixFunction` is verified to compute the maximum proper prefix-suffix at every position — that is, `π[q]` is not merely *a* proper prefix-suffix of `P[..q+1]` but the *longest* one (`IsMaxProperPrefixSuffix`). Two CLRS lemmas are proved explicitly in Dafny:

**Lemma 32.5** (Prefix-Function Iteration Lemma): if two lengths `alt < k` are both proper prefix-suffixes of the same prefix `P[..q+1]`, then `alt` is also a proper prefix-suffix of `P[..k]`. This captures the nesting of the border relation and is used inside the while loop to justify that jumping from `k` to `π[k-1]` never skips a valid candidate: any value between `π[k-1]` and `k` would have to nest inside `P[..k]`, contradicting the maximality of `π[k-1]`.

**Lemma 32.6** (Dropping the last character): if `P[..k]` is a proper prefix-suffix of `P[..q+1]`, then `P[..k-1]` is a proper prefix-suffix of `P[..q]` and `P[k-1] == P[q]`. This is used after the while loop to prove maximality of the chosen `k` via Corollary 32.7: any longer candidate `alt > k` would imply `alt-1` is a proper prefix-suffix of `P[..q]` with `P[alt-1] == P[q]`, which the while loop invariant rules out.

#### Verification of KMPMatcher

`KMPMatcher` is verified for both **soundness** (`forall x :: MatchAt(P, T, shifts[x])`) and **completeness** (`forall s :: MatchAt(P, T, s) ==> s in shifts`). Completeness is the harder property and requires two key ingredients:

**Maximality invariant**: at every point in the outer loop, `q` is the *longest* prefix of `P` that is a suffix of `T[..i]`. This is maintained by the inner while loop invariant stating that every longer candidate has already been ruled out as non-extendable by `T[i]`.

**`LemmaFallback`**: this is the key lemma that transports Lemma 32.5 from the pattern onto the text. Given that `P[..L]` matches `T[e-L..e]`, it proves that `π[L-1]` is the next valid suffix length and nothing between `π[L-1]` and `L` can match. It is called inside the while loop (with `L = q`) to maintain the maximality invariant across each fallback step, and after a full match (with `L = m`) to re-establish it after resetting `q := π[m-1]`.

With maximality established, completeness follows: if `MatchAt(P, T, s)` and `s + m = i + 1`, then `P[..m] == T[i+1-m..i+1]`, which by maximality forces `q = m` at that iteration, so the shift is recorded.

#### Verification of GrepLinesKMP

As in the naive version, `matching_indices` is a ghost sequence used to formally specify order preservation and index correctness. The `IsOrdered` predicate (also used for `shifts` and `offsets`) keeps these invariants concise. Offsets monotonicity (`IsOrdered(offsets)`) is proved in `SplitIntoLinesWithOffsets` and passed as a precondition to `GrepLinesKMP`, simplifying the inner loop reasoning.

The soundness postcondition `forall i :: IsSubstring(word, matching_lines[i])` is proved by showing that for each recorded shift `s` within line `li`, `MatchAt(word, lines[li], s - offsets[li])` holds - the match in the buffer translates directly to a match within the line because `buffer[offsets[li]..offsets[li]+|lines[li]|] == lines[li]`.

Completeness of `GrepLinesKMP` (every matching line is returned) is not formally verified. It holds theoretically by the completeness of `KMPMatcher` combined with the fact that every intra-line match appears as a shift in the buffer, and remains as future work.

## Conclusion

This project successfully delivers two formally verified file-manipulation utilities in Dafny. The reverse utility achieves clean byte-level correctness: the output file contains exactly the same bytes as the input, reordered by line, with no bytes added or lost. The naive grep provides a fully verified implementation including soundness, completeness, and `IsFirstOccurrence`. 

The KMP implementation required explicit formalization of CLRS Lemmas 32.5 and 32.6, and the `LemmaFallback` lemma which applies the prefix-suffix nesting property to text matches, allowing `ComputePrefixFunction` to be verified for maximality and `KMPMatcher` to achieve full soundness and completeness. The single-pass architecture of `GrepLinesKMP` demonstrates a practical advantage of returning all matches over the naive per-line approach.

## References

[1] Thomas H Cormen, Charles E Leiserson, Ronald L Rivest, and Clifford Stein. _Introduction to algorithms_. MIT press, 2009.

[2] Donald E Knuth, James H Morris, Jr, and Vaughan R Pratt. "Fast pattern matching in strings". _SIAM journal on computing_, 6(2):323–350, 1977.
