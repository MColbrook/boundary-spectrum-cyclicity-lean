# Cyclicity of the boundary spectrum for positive semigroups

A Lean 4 formalization of the results of Wolfgang Arendt and Matthew J. Colbrook.

Let $A$ be a resolvent-positive linear relation on a complex Banach lattice, with nonempty spectrum. Its spectral bound $s=\sup\{\operatorname{Re}z:z\in\sigma(A)\}$ is finite and belongs to $\sigma(A)$. For every $\beta\in\mathbb R$ and $k\in\mathbb Z$,

$$
 s+i\beta\in\sigma(A)\quad\Longrightarrow\quad s+ik\beta\in\sigma(A).
$$

Here resolvent positivity means that the shifted inverse exists as a bounded positive operator for all sufficiently large real parameters. The relation may be multivalued or have nondense domain. [Formal statements](Challenge.lean) · [Proofs](Solution.lean)

## Principal results

| Result | Lean declaration |
|---|---|
| Boundary cyclicity for resolvent-positive relations | `CyclicityPalo.resolventPositive_boundaryCyclicity` |
| Application to generators of positive strongly continuous semigroups | `CyclicityPalo.positiveC0Semigroup_boundaryCyclicity` |
| Geometry of the boundary spectrum | `CyclicityVerified.boundary_geometry` |
| Rotations with a Volterra perturbation | `CyclicityExamples.rotations_with_volterra_perturbation` |
| Asymptotic behaviour of positive semigroups (Theorem 4.4) | `CyclicityPalo.positiveC0Semigroup_asymptotics` |

The geometric corollary shows that bounded boundary ordinates consist of zero alone, and that accumulation at zero forces the entire vertical line through $s$ into the spectrum. In the Volterra example the boundary spectrum is $i\mathbb Z$, every eigenspace is trivial, each spectral point is an essential singularity of the resolvent, and $\|aR(a,A)\|=e^{1/a}$ for every real $a>0$. The example statement specifies the cylinder rotations, the interval integral and the strong generator domain. [Example statement](ExampleChallenge.lean) · [Example proof](ExampleSolution.lean) · [Full mathematical scope](CLAIMS.md)

At spectral bound zero, right norm continuity at one positive time implies that zero is the only imaginary spectral value. If it is isolated, the semigroup decays exponentially on one closed invariant summand and the generator on the other has spectrum $\{0\}$. [Statement](AsymptoticChallenge.lean) · [Proof](AsymptoticSolution.lean)

## Checking the release

The project pins Lean **4.35.0** and the matching Mathlib release. Run the commands from the project directory. The full stock Comparator run uses Linux with the pinned Elan toolchain and support for its sandbox. [Toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [Verification driver](verify.py)

```sh
python3 verify.py --audit
python3 verify.py
```

The first command audits the packaged sources and check records offline. The second runs the Lean builds, axiom queries and three stock Comparator configurations. To repeat the production-kernel checks as well, point the driver at the directory containing the pinned checker binaries. [Check details](VERIFICATION.md) · [Machine-readable results](verification.json)

```sh
python3 verify.py --checkers /path/to/checker/bin
```

## Attribution and review

The sequence-quotient construction follows Lotz. The phase operator and interpolation argument follow Dobrick’s work as adapted by Arendt and Colbrook. The proofs use Mathlib and 41 modules ported from BanLat for Banach-lattice duality, real biduals, quotient lattices and lattice functional calculus. The offline port checker validates the source transformations and upstream license against a supplied upstream archive. [BanLat attribution](BanLatPort/NOTICE) · [Port checker](tools/check_banlat.py) · [Project metadata](formalization.yaml)

The authors report checking the original theorem statements. Matthew J. Colbrook also reports checking the new Theorem 4.4 statement. AI reviewers also compared the statements with the mathematical arguments and examined selected proof modules, recording overlapping authorship where applicable. The kernel results and review scopes are detailed in the verification record. [Verification and review](VERIFICATION.md) · [License](LICENSE)
