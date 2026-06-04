# MFS Project 2

## Group Elements

- up202207540 Lucas Faria
- up202208345 Pedro Gonçalo Oliveira
- up202207301 Vítor Pires

## Accomplished Work
Describe the work you have accomplished so far, and any work you have left to do. Describe also any extras you have implemented beyond the requirements.

### Grep Naive

#### Algorithm
The naive string matching algorithm slides a window of size `|word|` over the
buffer, checking for a match at each position. For each position `i`, it compares
the word byte by byte against the buffer. If any byte mismatches, it advances to
position `i+1`. Time complexity is O(n*m) where n is the buffer size and m is the
word length.

#### Position Mode (-p flag)
The core `Grep` method searches a `seq<byte>` buffer for a `seq<byte>` word,
returning the position of the first occurrence or -1 if not found.

Both the word and buffer are represented as `seq<byte>` rather than `array<byte>`:
sequences allow clean slicing in specifications (e.g. `buffer[pos..pos+|word|]`),
and the word is immutable so there is no need for an array. The buffer comes from
a file read, so it is converted from `array<byte>` to `seq<byte>` once in
`ReadFileIntoBuffer` for uniform handling throughout.

The specification is built around three ghost predicates: `MatchAt`, `IsSubstring`,
and `IsFirstOccurence`. `Grep` is specified using `IsFirstOccurence`, which is
stronger than simply returning any match, as it guarantees the leftmost occurrence
is returned.

#### Unix Line Mode (default)
By default, the program mimics Unix grep: it prints all lines containing the word
rather than a position. This is toggled via the `-p` flag which switches to
position mode.

The buffer is split into lines by `SplitIntoLines`. Each line includes its
terminating `\n` byte. This design decision is intentional: it allows
`MergeLines(lines) == buffer` to hold as the key correctness property of the
split, formally guaranteeing no bytes are lost or invented. The last line is the
exception, as it may or may not end with `\n` (EOF), handled explicitly after the
loop.

`LineContainsWord` is a thin wrapper that passes each line as a buffer to `Grep`,
reusing the verified naive algorithm directly. `GrepLines` then iterates over all
lines, collecting those where `LineContainsWord` returns true.

#### Verification of GrepLines
`GrepLines` uses a ghost sequence `matching_indices` to formally specify order
preservation. Line content alone cannot distinguish duplicate lines, so indices
are necessary to prove the result preserves the original ordering of the input.