# The discrepancy of the Kolakoski sequence is unbounded

This is a Lean 4 proof of a theorem about the Kolakoski sequence `1, 2, 2, 1, 1, 2, 1, 2, 2, 1, …`,
the sequence of 1s and 2s that begins with 1 and is its own sequence of run lengths.

Let `D(n)` be the number of 2s minus the number of 1s among the first `n` terms.

## What is proved

`Challenge.lean` states three theorems. `Solution.lean` proves them.

| Declaration | Statement |
| --- | --- |
| `Kolakoski.existsUnique_isKolakoski` | Exactly one sequence satisfies the definition `IsKolakoski`. |
| `Kolakoski.K_rate` | For every `N ≥ 2` there are `p, q ≤ N` with `log₂ log₂ N < 6150 (D(p) - D(q))`. |
| `Kolakoski.D_unbounded` | For every `B` there is an `n` with `\|D(n)\| > B`. |

The second theorem says that the maximum minus the minimum of `D` on `{0, …, N}` is greater than
`log₂ log₂ N / 6150`.

**What is not proved.**

- The theorems are about the range of `D`, that is, about `|D|`. They do not say that `D` is
  unbounded above, or that it is unbounded below.
- They say nothing about the frequency of the letter 1. Whether it exists and equals 1/2 is open.
- The lower bound is far below what computations show.

## The source

Johnny Paglino, *The discrepancy of the Kolakoski sequence is unbounded*, December 2026,
hexagon:2612.09294. `K_rate` is part (b) of its main theorem, and `D_unbounded` is the last sentence
of that theorem. Part (a), which gives an explicit `N` for each `B`, is proved here for a class of
sequences that contains the Kolakoski sequence (`Kolakoski.Internal.RG.Sys.range_note`), but it is not
one of the three compared statements. The remark in the paper about a proof without the factor bound
is not formalized. `existsUnique_isKolakoski` is not a theorem of the paper; it shows that the
definition used here determines the sequence.

The paper numbers terms from 1. This project numbers terms, positions and runs from 0. `D(n)` is the
same number in both.

A preprint by C. Liu and C. Liu (hexagon:2612.05053), dated 20 December 2026, also proves that `D` is
unbounded, together with stronger statements about local differences, and reports its own Lean proofs.
The paper discusses the relation. This project uses nothing from it.

## Files

| File in `KolakoskiDiscrepancy/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | The definitions of `Challenge.lean`, repeated | Section 1 |
| `Words.lean`, `Sequence.lean` | Run expansion, a construction of the sequence, its run ends | Lemma 2 |
| `Complexity.lean` | At most `64 ℓ⁵` factors of length `ℓ` | Lemma 5 |
| `System.lean` | The abstract setting and length control | Lemmas 3 and 4 |
| `Code.lean` | The injective code for positions, and the counting bound | Lemmas 6 and 7 |
| `Transfer.lean` | From chunks to averages over an initial segment | Lemma 8 |
| `Rate.lean` | The scales, the explicit bound and the rate | Proof of the main theorem |
| `Height.lean` | The Kolakoski sequence fits the abstract setting | Lemma 2 |
| `Main.lean` | The constructed sequence is the only one that satisfies `IsKolakoski`; the results for it | |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The result was discovered with AI research tools, directed by the author. The text of the paper and the
Lean files were written mainly by AI tools. AI systems refereed the proof in the paper. **No person has
checked the proof line by line, and there has been no peer review.** The author relies on the formal
proof for the details.

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The three `sorry`s in `Challenge.lean` are deliberate:
that file only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
