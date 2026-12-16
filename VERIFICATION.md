# Verification record

The default Lean kernel and NanoDa accepted all three comparisons. Palomar’s pinned production checker, `con-ron`, also accepted the same three Solution exports in verified mode. Each export contains the definitions and proofs on which its public theorems depend. [Machine-readable results](verification.json)

| Comparator target | Public declarations | Declarations accepted by `con-ron` | Solution export SHA-256 |
|---|---:|---:|---|
| Boundary cyclicity, semigroups and geometry | 36 | 55,843 | `af82ce2348ff0c04407f3fc51a4d2f9a83d972644a45efd418dd2209c7250285` |
| Rotations with a Volterra perturbation | 1 | 45,741 | `39bb92df6e76b3728740c868748ff385bdeb2e2d495cdc68610f288f5c00a826` |
| Theorem 4.4 | 1 | 55,835 | `dbfc8ad2eb84cd3d05873e02bd3ae681d04893d007ebf68393162326f24c545a` |

## What Comparator checked

The released local import closure comprises 125 modules, including 41 BanLat modules. The main Challenge states Theorem 1.1, the positive-semigroup application, Corollary 4.1 and 33 supporting results. The example Challenge specifies both operators on the cylinder and the strong graph of their sum, then states the positive semigroup, inverse formula, spectrum, absence of eigenvectors, essential singularities and norm. Each Solution supplies proofs from mathematical definitions and supporting lemmas. The third Challenge imports only Mathlib, reproduces the required definitions from PaperDefinitions, and states both parts of Theorem 4.4 as one theorem. Each Challenge contains one proof placeholder per public theorem, outside the Solution import tree. All three configurations have empty definition-hole lists, so definitions used in theorem types are checked with their bodies. [Main Challenge](Challenge.lean) · [Main Solution](Solution.lean) · [Example Challenge](ExampleChallenge.lean) · [Example Solution](ExampleSolution.lean)

| Configuration | Challenge source SHA-256 |
|---|---|
| [Main](comparator.json) | `d8180b4d4c1bb0c9fecf9bb0f4ec3e8ec6c530249433ded5975ba7806b9d68ef` |
| [Example](comparator.example.json) | `48e9d059298677673ba82fb8d9cbed91fbc10e73215627025589d465792287df` |
| [Theorem 4.4](comparator.asymptotic.json) | `4b7f8ae0b44a6655c8a5532dd1f1be71040752f7c0a1084982ac9753e12d7aa8` |

The main Challenge is 346 lines and 17,537 bytes. Its length exceeds Palomar’s 300-line advisory threshold and falls within the hard limits of 1,000 lines and 100 KiB. The example Challenge is 67 lines and 3,691 bytes. The self-contained Theorem 4.4 Challenge is 112 lines and 5,064 bytes. [Source digests and checks](verification.json)

## Axiom checks

An independent offline build on Windows with Lean 4.35.0 recompiled the original 111 modules and reproduced the original 90 axiom reports. A fresh export of each original Challenge and Solution matched the corresponding Linux export byte for byte. The Comparator verdicts above are from Linux, where the stock launcher runs its sandbox. [Verification data](verification.json)

A complete Linux rerun on 16 December 2026 passed all project targets and all 91 live axiom reports. All six export digests and all three independent-kernel declaration counts matched the verification record.

The third comparison was run on Linux with the same compiler and dependency revisions. The new [axiom query](AsymptoticAxioms.lean) reported exactly `propext`, `Classical.choice` and `Quot.sound`. The [Challenge](AsymptoticChallenge.lean) is separate from the [Solution](AsymptoticSolution.lean). The Challenge now includes its own mathematical definitions and imports only Mathlib. Comparator accepts it against the unchanged Solution. Inlining the definitions changes the Challenge export hash to `8c90b281420814861ba699e1c65a86b50cf5f974b0d1d14902273ff49f2d844e`; the Solution export hash is unchanged.

Each comparison permits `propext`, `Classical.choice` and `Quot.sound`. All 36 main declaration reports passed. The example audit checked 44 declarations, including the public example, the bounded-generator and matrix results, the direct sum of rotations, and the precise binomial asymptotic. A further ten reports cover the ordered lift’s norm and deductions from cited realization and Markov examples. These counts describe the named queries in each audit. [Main supporting queries](Axioms.lean) · [Principal queries](FullAxioms.lean) · [Example queries](ExampleAxioms.lean) · [Supplemental queries](AdditionalAxioms.lean) · [Recorded results](verification.json)

The ordered lift is the positive unital algebra action actually used in the main proof. The main argument uses $\|\Phi(T)\|\leq4\|T\|$ for continuity and obtains spectral inclusion by preserving inverses. A separate theorem proves the stronger equality $\|\Phi(T)\|=\|T\|$ for every bounded complex-linear $T$ on the same ordered extension. The proof tests the two real operator blocks against pairs of real functionals, repeats the dual estimate on the bidual and uses constant sequences for the reverse norm inequality. [Lift](OrderBidualExtension.lean) · [Pairing estimates](ComplexPairDuality.lean) · [Norm equality](ContractiveLift.lean)

## Reproduction

The exports use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Lake manifest pins all transitive Lean packages. Palomar’s verifier revision `e54accd4d2753bddebc7a485cad6f6ca73ec6df5` selects the independent checker binaries from Lean release `v4.37.0-rc2` for these exports. All three `con-ron --jobs=2 --verified` runs returned acceptance. [Toolchain](lean-toolchain) · [Manifest](lake-manifest.json) · [Production checker pins and receipts](verification.json)

```sh
python3 verify.py --audit
python3 verify.py
python3 verify.py --checkers /path/to/checker/bin
```

The offline audit checks the packaged files and recorded results. The standard verification builds the source, runs the axiom queries and runs all three stock Comparator configurations. With the optional checker binaries, the driver gives Comparator and the production checker the same exports, then compares the export digests and accepted declaration counts with the recorded values. [Verification driver](verify.py)

## Mathematical review and scope

Wolfgang Arendt and Matthew J. Colbrook report checking the original formal statements. Theorem 4.4 has had AI review of its statement and proof. The reviewers did not author the final theorem or its statement, but contributed supporting lemmas on projections and restrictions. On 16 December 2026, Matthew J. Colbrook confirmed that he had reviewed this additional statement. AI reviewers examined the relation and semigroup hypotheses, the geometry quantifiers, the filter and spectral maximum principle, the Volterra generator domain and formulas, and the duality argument for the ordered lift. Some reviewers also authored supporting components, including the affine spectral reduction or the imported ordered action. [Project metadata](formalization.yaml) · [Claim-by-claim scope](CLAIMS.md)

The historical survey and the construction of semigroups cited from Derndinger and Glück are external mathematical sources. The code proves the consequences used here from explicit hypotheses, including the boundary of a prescribed imaginary spectrum and spectral membership of $2i$ under the eigenvalue data of Glück’s positive contraction example. [Realization consequence](RealizationConsequence.lean) · [Markov consequence](MarkovConsequence.lean)
