-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Definitions

Objects of the paper *Potential automorphy of all symmetric powers in arbitrary weight over CM
fields and joint Sato–Tate* that the formalized statements refer to. All of them are explicit
finite data: labelled weights, strings of a local parameter, explicit matrices and one explicit
Weierstrass curve. Automorphic representations, Galois representations and p-adic Hodge theory
do not appear: the statements formalize the paper's combinatorial, algebraic and analytic steps.
-/

@[expose] public section

namespace SymPowCM

/-! ## Section 2: labelled weights -/

/-- Labelled weights of `Sym^a` of a binary with labels `h, h + m` at one embedding
(Sections 2.1 and 7.2): the multiset of `(a - i) h + i (h + m)` for `0 ≤ i ≤ a`. -/
def symLabels (a : ℕ) (h : ℤ) (m : ℕ) : Multiset ℤ :=
  (Multiset.range (a + 1)).map fun i : ℕ => ((a : ℤ) - i) * h + (i : ℤ) * (h + m)

/-- Section 2.2: the shift `j n m + b - a h` prescribed on the lift of `τ` indexed by `(j, b)`,
where `n = a + 1`. -/
def liftShift (a m : ℕ) (h : ℤ) (j b : ℕ) : ℤ :=
  ((j * (a + 1) * m + b : ℕ) : ℤ) - (a : ℤ) * h

/-- Section 2.2: the labelled weights of the induction over the `d` lifts of the chosen member `τ`
(lifts indexed by `0 ≤ j < d / m`, `0 ≤ b < m`): each shift plus the labels of `Sym^a` at `τ`. -/
def tauLabels (a d m : ℕ) (h : ℤ) : Multiset ℤ :=
  (Multiset.range (d / m)).bind fun j => (Multiset.range m).bind fun b =>
    (symLabels a h m).map fun x => liftShift a m h j b + x

/-- Section 2.2: the labelled weights over the conjugate embeddings of the same lifts: the shift
complementary to `liftShift` with sum `N - 1 - a w`, `N = 2 d (a + 1)`, plus the labels of
`Sym^a` at `cτ`, where the binary has labels `h', h' + m'`. -/
def conjLabels (a d m m' : ℕ) (h h' w : ℤ) : Multiset ℤ :=
  (Multiset.range (d / m)).bind fun j => (Multiset.range m).bind fun b =>
    (symLabels a h' m').map fun x =>
      ((2 * d * (a + 1) : ℕ) : ℤ) - 1 - (a : ℤ) * w - liftShift a m h j b + x

/-- Section 2.2: all labelled weights of `s = Ind (S ⊗ θ)` at one real embedding. -/
def inducedLabels (a d m m' : ℕ) (h h' w : ℤ) : Multiset ℤ :=
  tauLabels a d m h + conjLabels a d m m' h h' w

/-! ## Section 6.2: a special string -/

/-- Section 6.2: the diagonal arithmetic Frobenius of a special string of length `j`, with entries
`c · s ^ (j - 1 - 2 i)` for `0 ≤ i < j`. In the paper `s = Q ^ (1/2)` and `c = Q ^ (-(N-1)/2)`,
so the entries are `Q ^ (-(N-1)/2) · Q ^ ((j-1)/2 - i)`. -/
def stringFrob {K : Type*} [Field K] (j : ℕ) (c s : K) : Matrix (Fin j) (Fin j) K :=
  Matrix.diagonal fun i => c * s ^ ((j : ℤ) - 1 - 2 * (i : ℤ))

/-- Section 6.2: the strictly upper triangular Jordan block with first superdiagonal `x`. -/
def jordanNil {K : Type*} [Field K] (j : ℕ) (x : K) : Matrix (Fin j) (Fin j) K :=
  fun r t => if (t : ℕ) = (r : ℕ) + 1 then x else 0

/-! ## Section 7.2: strings of a local parameter -/

/-- Section 7.2: the Weil support of one string. A string is `(type, j - 1, b)`: a Weil type, its
length minus one and its real center `b`. Its exponents are `b + (j - 1)/2 - i`, `0 ≤ i < j`;
they are recorded doubled, as `2 b + (j - 1) - 2 i`, each with the type. -/
noncomputable def stringWeights {T : Type*} (s : T × ℕ × ℝ) : Multiset (T × ℝ) :=
  (Multiset.range (s.2.1 + 1)).map fun i : ℕ => (s.1, 2 * s.2.2 + s.2.1 - 2 * (i : ℝ))

/-! ## Section 4.2: the Legendre curve -/

/-- Section 4.2: the Legendre curve `y^2 = x (x - 1) (x - λ)`, i.e. `a₂ = -(1 + λ)`, `a₄ = λ`. -/
def legendreCurve {R : Type*} [CommRing R] (l : R) : WeierstrassCurve R :=
  { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

/-! ## Section 8.2: characters of `U(2)` -/

/-- Section 8.2: the irreducible character `det^l · tr Sym^a` of `U(2)` on a class with
eigenvalues `x, y`: `(x y)^l · Σ_{i ≤ a} x^(a-i) y^i`. -/
noncomputable def u2Char (l : ℤ) (a : ℕ) (x y : ℂ) : ℂ :=
  (x * y) ^ l * ∑ i ∈ Finset.range (a + 1), x ^ (a - i) * y ^ i

end SymPowCM
