# advent-of-agda2026

## Compile

Assuming Agda is available (see Installation section),
```bash
agda --compile advent-of-agda2026.agda
```

The `--compile` flag creates via the GHC backend a binary file in the top-level folder.

## Run

After compiling, run the executable from the project root with `-d DAY`. For example, to run Day 1:

```bash
./advent-of-agda2026 -d 1
```

Each day lives in `src/DayN.agda` and exposes `program`.
`src/App.agda` reads the required `-d DAY` option and delegates to that day.

## Install Agda

If using [nix](https://nixos.org/), a [flake.nix](flake.nix) file is provided as part of the repo that will make Agda and it's standard library available in a ephemeral nix shell. Just `cd` into the project and type
```bash
nix develop
```
(The same can be automated using `direnv`.)

It's also possible to compile directly through nix
```bash 
nix develop --command agda --compile advent-of-agda2026.agda
```

The latter is exactly the command executed on the CI (see CI/CD section).

See the [Agda official guide](https://agda.readthedocs.io/en/latest/getting-started/installation.html) for other installation options.

## CI/CD

This project uses github actions to ensure at every commit the agda files are compiled.

While Github Actions to work with Agda are available --- see [setup-agda](https://github.com/wenkokke/setup-agda) for example ---  in order to make local and remote compilation more consistent and aligned, nix has been used for the CI

## Day 2: verified optimisation

The pure implementation is in [src/Day2.agda](src/Day2.agda), with a
[parser](src/Day2/Parser.agda) and
[checked examples](src/Day2/Examples.agda) from the Haskell `Day2Spec.hs`.
Day 2 is not yet connected to the command-line dispatcher.

Check the implementation, proofs, parser, and examples together:

```bash
nix develop --command agda --safe src/Day2/Examples.agda
```

Every new module uses `--safe`: there are no postulates, holes, unsafe
termination overrides, or assumed optimality results. Distances use natural
numbers, avoiding negative distances and machine-integer overflow.
The public `Program` type requires at least one instruction; the internal
list algorithms also handle the empty list.

### Why the part 2 order is optimal

The public [puzzle statement](https://adventofcode.com/2026/day/2) supplies
the movement rules. The part 2 specification here follows the Haskell
solution and tests: freely rearrange all instructions, preserving duplicates,
to maximise total distance from red.

Assign each colour its distance from the starting red waypoint:

| Colour | orange | yellow | green | blue | violet | red |
| --- | --- | --- | --- | --- | --- | --- |
| Rank | 1 | 2 | 3 | 4 | 5 | 6 |

Red has rank **6**, because an instruction always moves to the *next*
matching waypoint. Descending rank therefore means
`red, violet, blue, green, yellow, orange`.

For a nonempty program of length `n), let `m` be its smallest rank.
The exact maximum is:

```text
6 × (n − 1) + m
```

To see the upper bound, take any ordering and any occurrence of its smallest
rank, at instruction `j`. A prefix ending at rank `m` travels
`m + 6w`, where `w` counts nonincreasing transitions between consecutive
instructions. There are only `j − 1` such transitions, so that prefix travels
at most `m + 6(j − 1)`. Each remaining instruction travels at most six.
Adding these bounds gives `m + 6(n − 1)`, for **every** ordering.

To attain it, sort the ranks as `r₁ ≥ r₂ ≥ … ≥ rₙ = m`.
The first move costs `r₁`; each subsequent move costs
`6 + rᵢ − rᵢ₋₁`, including equal colours. The sum telescopes to
`6(n − 1) + m`. Sorting is therefore a global optimum; the theorem does
not claim that the maximizing ordering is unique.

For example, `rybryb` has six instructions and minimum rank 2, so the
maximum is 32, attained by `rrbbyy`. Likewise, `vrvbvg` has minimum rank
3 and maximum 33, attained by `rvvvbg`.

### What the types guarantee

`optimise xs` returns an `Optimal xs` record containing the rearranged
instructions and proofs that they are a permutation of `xs` and travel
at least as far as **every** permutation. In particular, the theorem

```agda
maximal : ∀ xs ys → ys ↭ xs →
  totalDistance red ys ≤ totalDistance red (optimalRearrange xs)
```

replaces the randomized Haskell check with a statement covering every
finite program and every rearrangement.

The proof uses `upper-bound`, an invariant proved by induction for
arbitrary starting colours and arbitrary lists, and `attains-bound`,
which proves equality for descending lists. Permutation preserves both
length and minimum, connecting those two results.

Other checked guarantees include:

- `distance-first-hit`: movement agrees with an independent step-by-step
  specification that stops at the first matching waypoint.
- `first-hit-unique`: two such executions cannot disagree on distance.
- `distance-positive`, `distance≤6`, and `same-colour`: each move is
  between one and six, and equal colours require six steps.
- `length≤total` and `total≤budget`: a program of length `n` travels
  between `n` and `6n`.
- `sort-permutation`, `sort-count`, `sort-length`, and
  `sort-idempotent`: sorting preserves every multiplicity and length,
  and sorting twice changes nothing.
- `parse-render`: every typed program survives rendering and parsing.
  Parsing consumes the entire input and rejects empty or invalid programs.
  Like the Haskell parser, it does not trim whitespace.
- `closed-form` and `solve2Fast-correct`: the linear-time formula is
  equal to the answer from the certified rearrangement.

The explicit insertion sort keeps the sorting proofs small and readable;
it takes quadratic time in the worst case. `Day2.Parser.solve` uses the
linear-time `solve2Fast` for part 2, avoiding sorting when only the answer
is needed.

Finite decisions exhaustively prove the small facts about the six colours.
They are not a bounded search over programs: optimality is proved by
structural induction for lists of arbitrary length. The examples remain
useful regression checks, but they are separate from that general proof.
