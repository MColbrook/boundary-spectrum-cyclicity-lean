# Mathematical scope

The source is Wolfgang Arendt and Matthew J. Colbrook, *Cyclicity of the boundary spectrum for positive semigroups*, manuscript dated 10 December 2026, SHA-256 `746ace9dc34aa9c8a4d5118b8ad71d6ac3168e80ca1f41ae05e7df6d54d9ba8e`. The additional statement of Theorem 4.4 follows the revised manuscript dated 16 December 2026, label `thm:asymptotics`, TeX SHA-256 `2accdb42af2d892d685d50de1543bca8cd56b284e62644bc34c28bd7e017d8a0`, PDF SHA-256 `fe65aa385c10004afb18b6f9e3e4b3fab64559cfaf81ae759269d4a363e2a3c2`.

## Boundary cyclicity and the semigroup application

The relation $A$ is a complex linear subspace of $E\times E$, where $E$ is a complex Banach lattice. The statement specifies $E$ through a real Banach lattice $F$ and a real-linear isometry identifying $F$ with the real part of $E$. Each vector has unique real and imaginary parts. The norm is the lattice norm of the modulus, defined as a least upper bound of rotated real parts. For a graph point $(x,y)$, a bounded operator $R$ is the resolvent at $z$ precisely when $(x,y)\in A$ is equivalent to $R(zx-y)=x$ for every $x,y$. This specifies the whole shifted inverse. [Formal definitions and theorems](Challenge.lean)

| Claim | Hypotheses and conclusion |
|---|---|
| Theorem 1.1 | If $\sigma(A)$ is nonempty and every sufficiently large real $a$ admits a bounded positive resolvent, the real parts of spectral points have a finite least upper bound $s$, and $s\in\sigma(A)$. For every real $\beta$ and every signed integer $k$, membership of $s+i\beta$ implies membership of $s+ik\beta$. |
| Semigroup generators | A positive strongly continuous semigroup has positive Laplace resolvents for all sufficiently large real parameters. Its generator graph uses the right derivative in the original norm. Nonempty generator spectrum therefore gives the same conclusions. |
| Corollary 4.1 | The set $\Gamma=\{\beta\in\mathbb R:s+i\beta\in\sigma(A)\}$ is closed, contains zero and is stable under every integer dilation. It is bounded exactly when $\Gamma=\{0\}$. If zero is an accumulation point of $\Gamma$, then $\Gamma=\mathbb R$ and the boundary spectrum equals $s+i\mathbb R$. |

The three public results are implemented for the original graph and order hypotheses. [Solution](Solution.lean) · [Laplace integral](LaplaceProofs.lean) · [Generator graph](GeneratorProofs.lean) · [Boundary geometry](PaperGeometry.lean)

## Proof of Theorem 1.1

| Part of the argument | Formal content and source |
|---|---|
| Resolvent algebra and normalization | Resolvent identities, the shifted invertibility criterion, nonzero spectral mapping for a resolvent, closedness of the spectrum and closedness of a graph admitting a resolvent. For a positive bounded operator the real spectral radius is spectral. The graph argument gives the right half-plane, positivity of the real resolvent above the bound, and the reduction to spectral bound zero. A finite-dimensional relation with a nilpotent resolvent has empty spectrum and accounts for the nonempty-spectrum hypothesis. [Relation algebra](RelationProofs.lean) · [Order](LatticeProofs.lean) · [Normalization](NormalizeMain.lean) · [Closed graphs](SourceDetails.lean) · [Example](ExampleProofs.lean) |
| Approximate and common eigenvectors | At a boundary value one obtains a sequence of unit approximate eigenvectors. Taking bounded sequences modulo null sequences produces a common genuine eigenvector for the resolvent family. The construction retains its unit norm in the enlarged ordered space. Unitality of the algebra action gives spectral inclusion. [Approximation and quotient](ApproximateProofs.lean) · [Quotient lattice](QuotientLatticeProofs.lean) · [Ordered extension](OrderBidualExtension.lean) |
| Ordered bidual and phase | The enlargement is the complexification of the real sequence quotient’s bidual. Its action preserves positivity and the exact operator norm for arbitrary bounded complex-linear maps. A global invertible modulus-preserving map sends the modulus of the chosen eigenvector to that vector. The proof aligns both conjugate resolvent branches. [Norm equality](ContractiveLift.lean) · [Phase](PhaseIsometry.lean) · [Alignment](AlignmentProofs.lean) |
| Filter and binomial averages | Norm-convergent shifted resolvent expansions give the finite binomial averages. Coefficient positivity and telescoping order bounds supply the four limiting estimates for the average and its complement on the relevant vectors. [Resolvent expansions](FourierProofs.lean) · [Order estimates](FilterProofs.lean) · [Weights](FilterWeights.lean) · [Four limits](FilterSeries.lean) |
| Spectral maximum principle and pencil | The general spectral-radius maximum principle is proved for complex unital Banach algebras. The dominated affine pencil remains within the spectral bounds up to its boundary. Two applications to the averages establish the critical spectral value and preserve it under the contribution from the conjugated complementary pencil. [Maximum principle](VesentiniProofs.lean) · [Dominated pencil](DominatedPencil.lean) · [Criticality](AverageCriticality.lean) · [Spectral limit](IntegerLimit.lean) |
| Integer translation and passage to the limit | The variation for a single translation of the symmetric binomial coefficients equals twice the central weight. A signed shift by $k$ costs at most $2\lvert k\rvert$ times that weight. A finite bound gives decay and allows transfer of the limiting spectral value back to the original graph. A separate proof via Wallis’ product gives the central-weight asymptotic $(\pi n)^{-1/2}$. [Binomial estimates](BinomialProofs.lean) · [Translation](TranslationProofs.lean) · [Asymptotic](StirlingProofs.lean) · [Main proof](MainProof.lean) |

## The filter, critical pencil and translation estimates

After shifting the spectral bound to zero, write $R(z)$ for the lifted resolvent and choose the modulus-preserving phase $U$ associated with the common eigenvector at $i\beta$. For $n\geq0$, take $p_{n,j}=4^{-n}\binom{2n}{n+j}$ for $-n\le j\le n$, with value zero elsewhere. The average is

$$
F_n(z)=\sum_{j=-n}^n p_{n,j}\,U^{-j}R(z+ij\beta)U^j.
$$

For $\lambda>0$, $z=\lambda+i\eta$, and every vector $x$, the four estimates are

$$
\begin{aligned}
0&\le F_{n+1}(\lambda)\le F_n(\lambda)\le R(\lambda),\\
R(\lambda)-F_n(\lambda)&\le n\bigl(R(\lambda)-F_1(\lambda)\bigr),\\
\lvert F_n(z)x\rvert&\le F_n(\lambda)\lvert x\rvert,\\
\lvert (R(z)-F_n(z))x\rvert&\le (R(\lambda)-F_n(\lambda))\lvert x\rvert .
\end{aligned}
$$

The first two inequalities use the positive-operator order. The last two use the lattice modulus. [Filter weights](FilterWeights.lean) · [Four estimates](FilterSeries.lean)

At $\lambda=1$ write $S_n=F_n(1)$ and $D_n=R(1)-S_n$. For $n\geq1$ the parameter $1-1/n$ makes $S_n+(1-1/n)D_n$ map the modulus of the common unit eigenvector to a vector above it. The spectral-radius bound on the unit disk and the maximum principle give $1\in\sigma(S_n)$. To transfer this spectral value to $z_k=1+ik\beta$, set

$$
B_{n,k}=U^kS_nU^{-k},\qquad C_{n,k}=R(z_k)-F_n(z_k).
$$

Conjugation gives $1\in\sigma(B_{n,k})$. The bounds by $S_n$ and $D_n$ give $1\in\sigma(B_{n,k}+\zeta C_{n,k})$ for $\lvert\zeta\rvert\le1$, including $\zeta=1$. The sum $B_{n,k}+C_{n,k}$ tends to $R(z_k)$ in operator norm. Indeed, the one-step variation of the coefficients equals $2p_{n,0}$, and their total variation under a signed integer shift $k$ is at most $2\lvert k\rvert p_{n,0}$. Hence $\lVert B_{n,k}-F_n(z_k)\rVert\le 2\lvert k\rvert p_{n,0}\lVert R(1)\rVert$, and $(n+1)p_{n,0}^2\le1$ supplies decay. Closedness under this limit gives $1\in\sigma(R(z_k))$, which transfers $ik\beta$ to the spectrum of the normalized relation. [Critical pencil](AverageCriticality.lean) · [Translation estimates](TranslationProofs.lean) · [Spectral limit](IntegerLimit.lean)

## Compared supporting declarations

The 33 supporting declarations in the main comparison cover the following specific steps. The configuration gives their fully qualified names, and the Challenge gives the exact constants and quantifiers. [Declaration list](comparator.json) · [Supporting statements](Challenge.lean)

| Supporting declarations | What is checked |
|---|---|
| Resolvent algebra and normalization | Uniqueness, factorization, inverse formula, resolvent identity, commutation, nonzero spectral mapping, the target equivalence, closedness of the spectrum, normalization, and the nilpotent example. |
| Approximation and order | A common eigenvector, unit approximate eigenvectors, the fixed spectral limit, the scalar disk midpoint estimate, the order telescoping estimate, and monotonicity of the spectral radius on positive operators. |
| Binomial averages | The coefficient formula, support, mass, peak bound, one-shift and general translation estimates, the limit, and the weighted translation bound. |
| Spectral pencils and semigroups | The Neumann series, the commutative and general spectral maximum principles, the closed pencil and the semigroup growth estimate. |
| Boundary geometry | Closed ordinates, the zero ordinate, bounded ordinates and accumulating ordinates. |

## Examples and consequences

| Subject | Formal content and source |
|---|---|
| Rotation and nonadditive boundary ordinates | The positive rotation group on $C(\mathbb R/2\pi\mathbb Z)$ has generator spectrum $i\mathbb Z$ and modes $e^{in\theta}$. Its periodic integral resolvent works for Banach-space-valued functions. The direct sum with a rotation of speed $\sqrt 2$ has boundary ordinates $\mathbb Z\cup\sqrt 2\mathbb Z$. Every spectral point is an eigenvalue, while $1+\sqrt 2$ lies in neither progression. [Rotation](RotationProofs.lean) · [Positivity](SourceDetails.lean) · [Resolvent and spectrum](RotationSpectrum.lean) · [Direct sum](RotationSum.lean) |
| Boundary realizations | If a given nonempty spectrum equals $i\Gamma$, the bound is zero and $\Gamma$ is its set of boundary ordinates. For $\Gamma=\{0\}\cup(-\infty,-1]\cup[1,\infty)$, the set is closed, zero is its only isolated point, and every integer dilation leaves it invariant in the sense $k\Gamma\subseteq\Gamma$. Existence of the semigroups realizing the prescribed boundary sets is attributed to Derndinger and Glück. [Gapped set](SourceDetails.lean) · [Deductions from a realization](RealizationConsequence.lean) |
| Bounded generators, matrices and a multiplication operator | For bounded resolvent-positive $A$ on a nonzero space, the boundary spectrum is $\{s(A)\}$. For $t>0$, the peripheral spectrum of $e^{tA}$ is $\{e^{ts(A)}\}$. The proof establishes exponential spectral mapping in a unital complex Banach algebra. Real finite matrices with nonnegative off-diagonal entries generate positive exponential semigroups and satisfy the same peripheral conclusion. Multiplication by $-x$ on $C[0,1]$ is resolvent positive, has spectrum $[-1,0]$, and has zero as an accumulation point. [Bounded examples](BoundedExamples.lean) |
| Glück’s Markov example | Given a positive contraction semigroup with a nonzero generator eigenvector at $i$ and trivial eigenspace at $2i$, the spectral bound is zero and $2i$ is spectral. The semigroup and the exceptional eigenspace properties are supplied by the cited example. [Conditional deduction](MarkovConsequence.lean) |
| Rotations with a Volterra perturbation | The separate public theorem constructs and analyzes the product semigroup on the cylinder. Its individual conclusions are given below. [Example Challenge](ExampleChallenge.lean) · [Example Solution](ExampleSolution.lean) |

## The Volterra example

On $C(\mathbb T\times[0,1])$, let $T(t)$ translate the angular variable by $+t$, let $D_\theta$ be its strong generator, and let $V$ integrate from zero to $x$ in the second variable. Currying is a complex-linear isometry from the cylinder to the space of continuous $C[0,1]$-valued functions of the angle. [Cylinder model](CylinderModel.lean)

| Claim | Formal content and source |
|---|---|
| Generator and positivity | On the domain of $D_\theta$, the sum $A=D_\theta+V$ is the generator of the positive strongly continuous semigroup $e^{tV}T(t)$. The theorem specifies the identity, composition, strong continuity, pointwise positivity and the full strong generator graph. [Semigroup](VolterraSemigroup.lean) |
| Resolvent and power norms | For $z\notin i\mathbb Z$, the one-period integral gives $Q=R(z,D_\theta)$. The operators $V$ and $Q$ commute. The interval and fiberwise power norms are $1/m!$, and $R(z,A)=Q(I-VQ)^{-1}=\sum_{m\geq0}Q^{m+1}V^m$ in operator norm. For positive real parameters the resolvent preserves the pointwise positive cone. [Volterra powers](VolterraProofs.lean) · [Fiberwise estimates](VolterraModes.lean) · [Factorization and series](VolterraExample.lean) |
| Modes, spectrum and singularities | For $e_n(\theta,x)=e^{in\theta}$, the output of $R(z,A)$ is $e^{in\theta}(z-in)^{-1}\exp(x/(z-in))$. The spectrum equals $i\mathbb Z$. At each $in$ the operator-valued resolvent is analytic on a punctured neighborhood and fails to be meromorphic at the center. Evaluation of the mode at $(0,1)$ detects the essential singularity. [Modes](VolterraExample.lean) · [Spectrum](VolterraSpectrum.lean) · [Analyticity](ResolventAnalytic.lean) · [Singularities](VolterraGrowth.lean) |
| Eigenspaces and growth | Fourier coefficients and the Volterra integral’s trivial eigenspaces give empty point spectrum for $A$. For every real $a>0$, $\lVert aR(a,A)\rVert=e^{1/a}$, so the scaled norm tends to infinity as $a\downarrow0$. [Fourier argument](VolterraFourier.lean) · [Norm and divergence](VolterraGrowth.lean) |

## Asymptotic behaviour of positive semigroups (Theorem 4.4)

The statement uses the same complex Banach lattice, positive $C_0$-semigroup and strong generator graph as the main theorem. The supremum of the real parts of the spectrum is zero. We assume right continuity in operator norm at some $t_0>0$. This is continuity of the operator-valued map on $[t_0,\infty)$ at its left endpoint. The independent Challenge reproduces these definitions and imports only Mathlib. [Statement](AsymptoticChallenge.lean) · [Proof-side definitions](PaperDefinitions.lean)

1. The intersection of the spectrum with the imaginary axis is exactly $\{0\}$. This conclusion uses no isolation assumption.
2. Suppose some open ball about zero contains no other spectral point. The two closed complex subspaces are complementary and invariant under every $T(t)$ for $t\geq 0$. The estimate $\|T(t)x\|\leq M e^{-\varepsilon t}\|x\|$ holds with the same $M\geq1$ and $\varepsilon>0$ for all $x\in E_1$ and $t\geq0$. It is equivalent to the operator norm bound on the restriction. On $E_2$ the restricted operators agree with $T(t)$ for nonnegative time. The strong generator of this restriction has spectrum exactly $\{0\}$.

The Lean proof uses boundary cyclicity and the bicommutant of the semigroup and $R=(1-A)^{-1}$. For a character with $\varphi(R)\ne0$ the scalar orbit is $\exp(t(1-1/\varphi(R)))$. Integer multiples of a nonzero imaginary spectral point would contradict right norm continuity. If zero is isolated, the Riesz projection of $R$ at one separates the two summands. Characters annihilating $R$ vanish on $T(1)$. The time-one operator on the complementary summand has spectral radius less than one. These arguments give the conclusions directly, without requiring the general eventual norm continuity theorems cited in the paper. [Character argument](CharacterEvolution.lean) · [Projection](JointProjection.lean) · [Splitting](InvariantSplit.lean) · [Complete proof](AsymptoticSolution.lean)

The constructions cited in the historical discussion remain mathematical attributions. The kernel checks the formal theorems, including the conditional deductions above. The verification record identifies the declaration lists covered by each check. [Verification record](VERIFICATION.md) · [Project provenance](formalization.yaml)
