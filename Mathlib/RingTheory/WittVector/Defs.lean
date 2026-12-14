/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Robert Y. Lewis, Aaron Liu
-/
module

public import Mathlib.RingTheory.WittVector.StructurePolynomial

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Witt vectors

In this file we define the type of `p`-typical Witt vectors and ring operations on it.
The ring axioms are verified in `Mathlib/RingTheory/WittVector/Basic.lean`.

For the special case `R = ZMod p`, the Witt vector ring `WittVector p R` is isomorphic to the
`p`-adic integers `ℤ_[p]`. Many properties of `ℤ_[p]` generalize to properties of Witt vectors.

A Witt vector `x : 𝕎 R` is represented an infinite sequence `ℕ → R` of elements of `R`.
When `R` has characteristic `p`, a Witt vector `(x0, x1, x2, ...)` is thought of as
the `p`-adic series `ω(x0) + p * ω(x1)^(1/p) + p^2 * ω(x2)^(1/p^2) + ...`,
where `ω(x)` is the Teichmüler representative for `x`.
The Teichmüler representatives satisfy
`ω(a * b) = ω(a) * ω(b)` and `ω(a + b) ≡ ω(a) + ω(b) (mod p)`.

To compute the components of sum of two series written like this, we reduce modulo powers of `p`.
Say we want to compute the components `(c0, c1, c2, ...)` of `c = a + b`.
This expands to `ω(c0) + p * ... = ω(a0) + p * ... + ω(b0) + p * ...`.
Reducing this mod `p`, we get `ω(c0) ≡ ω(a0) + ω(b0) (mod p)`, so `c0 = a0 + b0`.
Then to compute `c1`, substitute `c0` back into the equation giving
`ω(a0 + b0) + p * ω(c1)^(1/p) + p^2 * ... =
ω(a0) + p * ω(a1)^(1/p) + p^2 * ... + ω(b0) + p * ω(b1)^(1/p) + p^2 * ...`.
Then applying the lift of Frobenius and then reducing modulo `p^2` gives
`ω((a0 + b0)^p) + p * ω(c1) ≡ ω(a0^p) + p * ω(a1) + ω(b0^p) + p * ω(b1) (mod p^2)`.
Taking away the `ω`s and solving this equation gives `c1 = a1 + b1 + ((a0 + b0)^p - a0^p - b0^p)/p`.
Although `p` is zero in `R`, this does not cause a division by zero issue because after
expanding out `(a0 + b0)^p` and subtracting out the `a0^p` and `b0^p` terms all the remaining terms
have binomial coefficients divisible by `p`, which cancel out the `p` in the denominator.

In general, solving for the `n`th component of the sum of two Witt vectors
involves an equation of the form
`c0 ^ p ^ n + p * c1 ^ p ^ (n-1) + ... + p^n * cn =
a0 ^ p ^ n + p * a1 ^ p ^ (n-1) + ... + p^n * an +
b0 ^ p ^ n + p * b1 ^ p ^ (n-1) + ... + p^n * bn`,
and solving for the components of other ring operations involve similar looking equations.
Fortunately, it turns out these equations always have solutions with integer coefficients,
and this is proved in `Mathlib.RingTheory.WittVector.StructurePolynomial`.
We use this result to define several families of polynomials
associated to the ring operations on Witt vectors:

* `wittZero`
* `wittOne`
* `wittAdd`
* `wittNSMul`
* `wittZSMul`
* `wittSub`
* `wittMul`
* `wittNeg`
* `wittPow`
* `wittNatCast`
* `wittIntCast`

The `n`th polynomial in a family computes the `n`th component of the Witt vector
coming from the associated ring operation in terms of the arguments to that operation.
These polynomials are then used to define the ring operations on `WittVector`.

When `p` is nonzero in `R` the interpretation of Witt vectors as `p`-adic series breaks down,
however the same families of polynomials still work define ring operations on `WittVector`.

## Main definitions

* `WittVector p R`: the type of `p`-typical Witt vectors with coefficients in `R`.
* `WittVector.coeff x n`: projects the `n`th value of the Witt vector `x`.

## References

* {cite "Haze09"}[Hazewinkel, _Witt Vectors_]
* {cite "CL21"}[Commelin and Lewis, _Formalizing the Ring of Witt Vectors_]
-/

@[expose] public noncomputable section

/--
`WittVector p R` is the ring of `p`-typical Witt vectors over the commutative ring `R`,
where `p` is a prime number.

If `p` is invertible in `R`, this ring is isomorphic to `ℕ → R` (the product of `ℕ` copies of `R`).
If `R` is a ring of characteristic `p`, then `WittVector p R` is a ring of characteristic `0`.
The canonical example is `WittVector p (ZMod p)`,
which is isomorphic to the `p`-adic integers `ℤ_[p]`.
-/
structure WittVector (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] where
  /-- Construct a Witt vector `mk p x : 𝕎 R` from a sequence `x` of elements of `R`. -/
  mk (p) ::
  /--
  `x.coeff n` is the `n`th coefficient of the Witt vector `x`.

  This concept does not have a standard name in the literature.
  -/
  coeff : ℕ → R

/-- Construct a Witt vector `mk' x : 𝕎 R` from a sequence `x` of elements of `R`. -/
@[deprecated WittVector.mk (since := "2026-09-03")]
def WittVector.mk' {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (coeff : ℕ → R) : WittVector p R :=
  WittVector.mk p coeff

section Notation

open Lean.PrettyPrinter.Delaborator

/-- This prevents `mk p x` being printed as `{ coeff := x }` by `delabStructureInstance`. -/
@[app_delab WittVector.mk]
meta def WittVector.delabMk : Delab := delabApp

end Notation

variable {p : ℕ} [hp : Fact p.Prime]

/- We cannot make this `localized` notation, because the `p` on the RHS doesn't occur on the left
Hiding the `p` in the notation is very convenient, so we opt for repeating the `local notation`
in other files that use Witt vectors. -/
local notation "𝕎" => WittVector p -- type as `\bbW`

namespace WittVector

variable {R : Type*} [CommRing R]

@[ext]
theorem ext {x y : 𝕎 R} (h : ∀ n, x.coeff n = y.coeff n) : x = y := by
  cases x
  cases y
  simpa [funext_iff] using h

theorem coeff_surjective (n : ℕ) :
    Function.Surjective (fun (x : 𝕎 R) ↦ x.coeff n) :=
  fun x ↦ ⟨(mk p fun _ ↦ x), rfl⟩

variable (p)

@[simp]
theorem coeff_mk (x : ℕ → R) : (mk p x).coeff = x :=
  rfl

open MvPolynomial

section RingOperations

/-- The polynomials used for defining the element `0` of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittZero : ℕ → MvPolynomial (Fin 0 × ℕ) ℤ :=
  wittStructureInt p 0

/-- The polynomials used for defining the element `1` of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittOne : ℕ → MvPolynomial (Fin 0 × ℕ) ℤ :=
  wittStructureInt p 1

/-- The polynomials used for defining the addition of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittAdd : ℕ → MvPolynomial (Fin 2 × ℕ) ℤ :=
  wittStructureInt p (X 0 + X 1)

/-- The polynomials used for defining repeated addition of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittNSMul (n : ℕ) : ℕ → MvPolynomial (Fin 1 × ℕ) ℤ :=
  wittStructureInt p (n • X 0)

/-- The polynomials used for defining repeated addition of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittZSMul (n : ℤ) : ℕ → MvPolynomial (Fin 1 × ℕ) ℤ :=
  wittStructureInt p (n • X 0)

/-- The polynomials used for describing the subtraction of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittSub : ℕ → MvPolynomial (Fin 2 × ℕ) ℤ :=
  wittStructureInt p (X 0 - X 1)

/-- The polynomials used for defining the multiplication of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittMul : ℕ → MvPolynomial (Fin 2 × ℕ) ℤ :=
  wittStructureInt p (X 0 * X 1)

/-- The polynomials used for defining the negation of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittNeg : ℕ → MvPolynomial (Fin 1 × ℕ) ℤ :=
  wittStructureInt p (-X 0)

/-- The polynomials used for defining exponentiation of the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittPow (n : ℕ) : ℕ → MvPolynomial (Fin 1 × ℕ) ℤ :=
  wittStructureInt p (X 0 ^ n)

/-- The polynomials used for defining the natural numbers in the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittNatCast (n : ℕ) : ℕ → MvPolynomial (Fin 0 × ℕ) ℤ :=
  wittStructureInt p n

/-- The polynomials used for defining the integers in the ring of Witt vectors.
See the module docstring of `Mathlib.RingTheory.WittVector.Defs` for
an explanation of how this works. -/
def wittIntCast (n : ℤ) : ℕ → MvPolynomial (Fin 0 × ℕ) ℤ :=
  wittStructureInt p n

variable {p}

section peval

/-- An auxiliary definition used in `WittVector.eval`.
Evaluates a polynomial whose variables come from the disjoint union of `k` copies of `ℕ`,
with a curried evaluation `x`.
This can be defined more generally but we use only a specific instance here. -/
def peval {k : ℕ} (φ : ℕ → MvPolynomial (Fin k × ℕ) ℤ) (x : Fin k → ℕ → R) : ℕ → R :=
  fun n => aeval (Function.uncurry x) (φ n)

theorem peval_def {k : ℕ} (φ : ℕ → MvPolynomial (Fin k × ℕ) ℤ) (x : Fin k → ℕ → R) :
    peval φ x = fun n => aeval (Function.uncurry x) (φ n) := rfl

theorem peval_assoc {k l : ℕ}
    (φ : ℕ → MvPolynomial (Fin l × ℕ) ℤ)
    (x : Fin k → ℕ → R) (y : Fin l → ℕ → MvPolynomial (Fin k × ℕ) ℤ) :
    peval (peval φ y) x = peval φ (FinVec.etaExpand fun i => peval (y i) x) := by
  unfold peval
  conv =>
    enter [1, n]
    erw [comp_aeval_apply]
  simp [Function.uncurry_def]

theorem peval_X {k l : ℕ} (n : Fin k → Fin l)
    (φ : ℕ → MvPolynomial (Fin k × ℕ) ℤ)
    (x : Fin l → ℕ → R) :
    peval (peval φ (FinVec.etaExpand fun i c => X (n i, c))) x =
    peval φ (FinVec.etaExpand fun i => x (n i)) := by
  rw [peval_assoc]
  congr
  simp [peval_def]

theorem peval_X_0 {l : ℕ}
    (φ : ℕ → MvPolynomial (Fin 0 × ℕ) ℤ)
    (x : Fin l → ℕ → R) :
    peval (peval φ ![]) x = peval φ ![] :=
  peval_X ![] φ x

theorem peval_X_1 {l : ℕ} (n : Fin l)
    (φ : ℕ → MvPolynomial (Fin 1 × ℕ) ℤ)
    (x : Fin l → ℕ → R) :
    peval (peval φ ![fun c => X (n, c)]) x = peval φ ![x n] :=
  peval_X ![n] φ x

theorem peval_X_2 {l : ℕ} (n m : Fin l)
    (φ : ℕ → MvPolynomial (Fin 2 × ℕ) ℤ)
    (x : Fin l → ℕ → R) :
    peval (peval φ ![fun c => X (n, c), fun c => X (m, c)]) x = peval φ ![x n, x m] :=
  peval_X ![n, m] φ x

theorem peval_X_left {k : ℕ} (c : Fin k)
    (x : Fin k → ℕ → R) :
    peval (fun n => X (c, n)) x = x c := by
  simp [peval_def]

theorem aeval_peval_wittStructureInt_wittPolynomial {n : ℕ}
    {k : ℕ} (Φ : MvPolynomial (Fin k) ℤ) (x : Fin k → ℕ → R) :
    aeval (peval (wittStructureInt p Φ) x) (wittPolynomial p ℤ n) =
    aeval (fun i => aeval (x i) (wittPolynomial p ℤ n)) Φ := by
  rw [peval_def, ← comp_aeval_apply, aeval_wittStructureInt_wittPolynomial, comp_aeval_apply]
  simp [aeval_rename, Function.uncurry_def, Function.comp_def]

theorem aeval_peval_wittZero_wittPolynomial {n : ℕ} (x : Fin 0 → ℕ → R) :
    aeval (peval (wittZero p) x) (wittPolynomial p ℤ n) = 0 := by
  simp [wittZero, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittOne_wittPolynomial {n : ℕ} (x : Fin 0 → ℕ → R) :
    aeval (peval (wittOne p) x) (wittPolynomial p ℤ n) = 1 := by
  simp [wittOne, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittAdd_wittPolynomial {n : ℕ} (x : Fin 2 → ℕ → R) :
    aeval (peval (wittAdd p) x) (wittPolynomial p ℤ n) =
    aeval (x 0) (wittPolynomial p ℤ n) + aeval (x 1) (wittPolynomial p ℤ n) := by
  simp [wittAdd, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittSub_wittPolynomial {n : ℕ} (x : Fin 2 → ℕ → R) :
    aeval (peval (wittSub p) x) (wittPolynomial p ℤ n) =
    aeval (x 0) (wittPolynomial p ℤ n) - aeval (x 1) (wittPolynomial p ℤ n) := by
  simp [wittSub, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittNSMul_wittPolynomial {n m : ℕ} (x : Fin 1 → ℕ → R) :
    aeval (peval (wittNSMul p m) x) (wittPolynomial p ℤ n) =
    m • aeval (x 0) (wittPolynomial p ℤ n) := by
  simp [wittNSMul, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittZSMul_wittPolynomial {n : ℕ} {m : ℤ} (x : Fin 1 → ℕ → R) :
    aeval (peval (wittZSMul p m) x) (wittPolynomial p ℤ n) =
    m • aeval (x 0) (wittPolynomial p ℤ n) := by
  simp [wittZSMul, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittMul_wittPolynomial {n : ℕ} (x : Fin 2 → ℕ → R) :
    aeval (peval (wittMul p) x) (wittPolynomial p ℤ n) =
    aeval (x 0) (wittPolynomial p ℤ n) * aeval (x 1) (wittPolynomial p ℤ n) := by
  simp [wittMul, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittNeg_wittPolynomial {n : ℕ} (x : Fin 1 → ℕ → R) :
    aeval (peval (wittNeg p) x) (wittPolynomial p ℤ n) =
    -aeval (x 0) (wittPolynomial p ℤ n) := by
  simp [wittNeg, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittPow_wittPolynomial {n m : ℕ} (x : Fin 1 → ℕ → R) :
    aeval (peval (wittPow p m) x) (wittPolynomial p ℤ n) =
    aeval (x 0) (wittPolynomial p ℤ n) ^ m := by
  simp [wittPow, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittNatCast_wittPolynomial {n m : ℕ} (x : Fin 0 → ℕ → R) :
    aeval (peval (wittNatCast p m) x) (wittPolynomial p ℤ n) = m := by
  simp [wittNatCast, aeval_peval_wittStructureInt_wittPolynomial]

theorem aeval_peval_wittIntCast_wittPolynomial {n : ℕ} {m : ℤ} (x : Fin 0 → ℕ → R) :
    aeval (peval (wittIntCast p m) x) (wittPolynomial p ℤ n) = m := by
  simp [wittIntCast, aeval_peval_wittStructureInt_wittPolynomial]

/--
Let `φ` be a family of polynomials, indexed by natural numbers, whose variables come from the
disjoint union of `k` copies of `ℕ`, and let `xᵢ` be a Witt vector for `0 ≤ i < k`.

`eval φ x` evaluates `φ` mapping the variable `X_(i, n)` to the `n`th coefficient of `xᵢ`.

Instantiating `φ` with certain polynomials defined in
`Mathlib/RingTheory/WittVector/StructurePolynomial.lean` establishes the
ring operations on `𝕎 R`. For example, `WittVector.wittAdd` is such a `φ` with `k = 2`;
evaluating this at `(x₀, x₁)` gives us the sum of two Witt vectors `x₀ + x₁`.
-/
@[deprecated "write out `mk p (peval φ fun i => (x i).coeff)`" (since := "2026-12-11")]
def eval {k : ℕ} (φ : ℕ → MvPolynomial (Fin k × ℕ) ℤ) (x : Fin k → 𝕎 R) : 𝕎 R :=
  mk p (peval φ fun i => (x i).coeff)

end peval

instance : Zero (𝕎 R) :=
  ⟨mk p (peval (wittZero p) ![])⟩

instance : One (𝕎 R) :=
  ⟨mk p (peval (wittOne p) ![])⟩

instance : Add (𝕎 R) :=
  ⟨fun x y => mk p (peval (wittAdd p) ![x.coeff, y.coeff])⟩

instance : Sub (𝕎 R) :=
  ⟨fun x y => mk p (peval (wittSub p) ![x.coeff, y.coeff])⟩

instance : NSMul (𝕎 R) :=
  ⟨fun n x => mk p (peval (wittNSMul p n) ![x.coeff])⟩

instance : ZSMul (𝕎 R) :=
  ⟨fun n x => mk p (peval (wittZSMul p n) ![x.coeff])⟩

instance : Mul (𝕎 R) :=
  ⟨fun x y => mk p (peval (wittMul p) ![x.coeff, y.coeff])⟩

instance : Neg (𝕎 R) :=
  ⟨fun x => mk p (peval (wittNeg p) ![x.coeff])⟩

instance : Pow (𝕎 R) ℕ :=
  ⟨fun x n => mk p (peval (wittPow p n) ![x.coeff])⟩

instance : NatCast (𝕎 R) :=
  ⟨fun n => mk p (peval (wittNatCast p n) ![])⟩

instance : IntCast (𝕎 R) :=
  ⟨fun n => mk p (peval (wittIntCast p n) ![])⟩


theorem zero_def : (0 : 𝕎 R) = mk p (peval (wittZero p) ![]) := rfl

theorem peval_wittZero (x : Fin 0 → ℕ → R) : peval (wittZero p) x = coeff (0 : 𝕎 R) :=
  congrArg (peval (wittZero p)) (FinVec.etaExpand_eq x).symm

theorem one_def : (1 : 𝕎 R) = mk p (peval (wittOne p) ![]) := rfl

theorem peval_wittOne (x : Fin 0 → ℕ → R) : peval (wittOne p) x = coeff (1 : 𝕎 R) :=
  congrArg (peval (wittOne p)) (FinVec.etaExpand_eq x).symm

theorem add_def (x y : 𝕎 R) : x + y = mk p (peval (wittAdd p) ![x.coeff, y.coeff]) := rfl

theorem peval_wittAdd (x : Fin 2 → ℕ → R) : peval (wittAdd p) x = coeff (mk p (x 0) + mk p (x 1)) :=
  congrArg (peval (wittAdd p)) (FinVec.etaExpand_eq x).symm

theorem sub_def (x y : 𝕎 R) : x - y = mk p (peval (wittSub p) ![x.coeff, y.coeff]) := rfl

theorem peval_wittSub (x : Fin 2 → ℕ → R) : peval (wittSub p) x = coeff (mk p (x 0) - mk p (x 1)) :=
  congrArg (peval (wittSub p)) (FinVec.etaExpand_eq x).symm

theorem nsmul_def (n : ℕ) (x : 𝕎 R) : n • x = mk p (peval (wittNSMul p n) ![x.coeff]) := rfl

theorem peval_wittNSMul (n : ℕ) (x : Fin 1 → ℕ → R) :
    peval (wittNSMul p n) x = coeff (n • mk p (x 0)) :=
  congrArg (peval (wittNSMul p n)) (FinVec.etaExpand_eq x).symm

theorem zsmul_def (n : ℤ) (x : 𝕎 R) : n • x = mk p (peval (wittZSMul p n) ![x.coeff]) := rfl

theorem peval_wittZSMul (n : ℤ) (x : Fin 1 → ℕ → R) :
    peval (wittZSMul p n) x = coeff (n • mk p (x 0)) :=
  congrArg (peval (wittZSMul p n)) (FinVec.etaExpand_eq x).symm

theorem mul_def (x y : 𝕎 R) : x * y = mk p (peval (wittMul p) ![x.coeff, y.coeff]) := rfl

theorem peval_wittMul (x : Fin 2 → ℕ → R) : peval (wittMul p) x = coeff (mk p (x 0) * mk p (x 1)) :=
  congrArg (peval (wittMul p)) (FinVec.etaExpand_eq x).symm

theorem neg_def (x : 𝕎 R) : -x = mk p (peval (wittNeg p) ![x.coeff]) := rfl

theorem peval_wittNeg (x : Fin 1 → ℕ → R) : peval (wittNeg p) x = coeff (-mk p (x 0)) :=
  congrArg (peval (wittNeg p)) (FinVec.etaExpand_eq x).symm

theorem pow_def (n : ℕ) (x : 𝕎 R) : x ^ n = mk p (peval (wittPow p n) ![x.coeff]) := rfl

theorem peval_wittPow (n : ℕ) (x : Fin 1 → ℕ → R) :
    peval (wittPow p n) x = coeff (mk p (x 0) ^ n) :=
  congrArg (peval (wittPow p n)) (FinVec.etaExpand_eq x).symm

theorem natCast_def (n : ℕ) : (n : 𝕎 R) = mk p (peval (wittNatCast p n) ![]) := rfl

theorem peval_wittNatCast (n : ℕ) (x : Fin 0 → ℕ → R) :
    peval (wittNatCast p n) x = coeff (n : 𝕎 R) :=
  congrArg (peval (wittNatCast p n)) (FinVec.etaExpand_eq x).symm

theorem intCast_def (n : ℤ) : (n : 𝕎 R) = mk p (peval (wittIntCast p n) ![]) := rfl

theorem peval_wittIntCast (n : ℤ) (x : Fin 0 → ℕ → R) :
    peval (wittIntCast p n) x = coeff (n : 𝕎 R) :=
  congrArg (peval (wittIntCast p n)) (FinVec.etaExpand_eq x).symm

end RingOperations

instance : Inhabited (𝕎 R) :=
  ⟨0⟩

section WittStructureSimplifications

@[simp]
theorem wittZero_eq_zero (n : ℕ) : wittZero p n = 0 := by
  unfold wittZero
  refine (wittStructureInt_uniq_apply p 0 0 ?_ n).symm
  simp

theorem wittOne_eq_ite (n : ℕ) : wittOne p n = if n = 0 then 1 else 0 := by
  unfold wittOne
  refine (wittStructureInt_uniq_apply p 1 (fun n => if n = 0 then 1 else 0) (fun n => ?_) n).symm
  induction n with
  | zero => simp
  | succ n ih =>
    simp [wittPolynomial_succ_eq_expand, Pi.pow_def, hp.out.ne_zero, ih]

@[simp]
theorem wittOne_zero_eq_one : wittOne p 0 = 1 := by
  simp [wittOne_eq_ite]

@[simp]
theorem wittOne_pos_eq_zero (n : ℕ) (hn : 0 < n) : wittOne p n = 0 := by
  simp [wittOne_eq_ite, hn.ne']

@[simp]
theorem wittAdd_zero : wittAdd p 0 = X (0, 0) + X (1, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittAdd, map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW]

@[simp]
theorem wittSub_zero : wittSub p 0 = X (0, 0) - X (1, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittSub, map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW]

@[simp]
theorem wittMul_zero : wittMul p 0 = X (0, 0) * X (1, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittMul, map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW]

@[simp]
theorem wittNeg_zero : wittNeg p 0 = -X (0, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittNeg, map_intCastRingHom_wittStructureInt_eq_aeval_xInTermsOfW]

@[simp]
theorem constantCoeff_wittAdd (n : ℕ) : constantCoeff (wittAdd p n) = 0 := by
  apply constantCoeff_wittStructureInt p _ _ n
  simp

@[simp]
theorem constantCoeff_wittSub (n : ℕ) : constantCoeff (wittSub p n) = 0 := by
  apply constantCoeff_wittStructureInt p _ _ n
  simp

@[simp]
theorem constantCoeff_wittMul (n : ℕ) : constantCoeff (wittMul p n) = 0 := by
  apply constantCoeff_wittStructureInt p _ _ n
  simp

@[simp]
theorem constantCoeff_wittNeg (n : ℕ) : constantCoeff (wittNeg p n) = 0 := by
  apply constantCoeff_wittStructureInt p _ _ n
  simp

@[simp]
theorem constantCoeff_wittNSMul (m : ℕ) (n : ℕ) : constantCoeff (wittNSMul p m n) = 0 := by
  apply constantCoeff_wittStructureInt p _ _ n
  simp

@[simp]
theorem constantCoeff_wittZSMul (z : ℤ) (n : ℕ) : constantCoeff (wittZSMul p z n) = 0 := by
  apply constantCoeff_wittStructureInt p _ _ n
  simp

end WittStructureSimplifications

section Coeff

variable (R)

@[simp]
theorem zero_coeff (n : ℕ) : (0 : 𝕎 R).coeff n = 0 := by
  simp [zero_def, peval]

@[simp]
theorem one_coeff_zero : (1 : 𝕎 R).coeff 0 = 1 := by
  simp [one_def, peval]

@[simp]
theorem one_coeff_eq_of_pos (n : ℕ) (hn : 0 < n) : coeff (1 : 𝕎 R) n = 0 := by
  simp [one_def, peval, hn]

variable {p R}

@[deprecated FinVec.etaExpand_eq +typeChanged (since := "2026-12-11")]
theorem v2_coeff {p' R'} [Fact p'.Prime] [CommRing R'] (x y : WittVector p' R') (i : Fin 2) :
    (![x, y] i).coeff = ![x.coeff, y.coeff] i := by fin_cases i <;> simp

theorem add_coeff (x y : 𝕎 R) : (x + y).coeff = peval (wittAdd p) ![x.coeff, y.coeff] := rfl

theorem sub_coeff (x y : 𝕎 R) : (x - y).coeff = peval (wittSub p) ![x.coeff, y.coeff] := rfl

theorem mul_coeff (x y : 𝕎 R) : (x * y).coeff = peval (wittMul p) ![x.coeff, y.coeff] := rfl

theorem neg_coeff (x : 𝕎 R) : (-x).coeff = peval (wittNeg p) ![x.coeff] := rfl

theorem nsmul_coeff (m : ℕ) (x : 𝕎 R) : (m • x).coeff = peval (wittNSMul p m) ![x.coeff] := rfl

theorem zsmul_coeff (m : ℤ) (x : 𝕎 R) : (m • x).coeff = peval (wittZSMul p m) ![x.coeff] := rfl

theorem pow_coeff (m : ℕ) (x : 𝕎 R) : (x ^ m).coeff = peval (wittPow p m) ![x.coeff] := rfl

theorem add_coeff_zero (x y : 𝕎 R) : (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  simp [add_coeff, peval]

theorem mul_coeff_zero (x y : 𝕎 R) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  simp [mul_coeff, peval]

end Coeff

theorem vars_wittAdd (n : ℕ) : (wittAdd p n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittAdd_vars := vars_wittAdd

theorem vars_wittSub (n : ℕ) : (wittSub p n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittSub_vars := vars_wittSub

theorem vars_wittMul (n : ℕ) : (wittMul p n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittMul_vars := vars_wittMul

theorem vars_wittNeg (n : ℕ) : (wittNeg p n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittNeg_vars := vars_wittNeg

theorem vars_wittNSMul (m : ℕ) (n : ℕ) :
    (wittNSMul p m n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittNSMul_vars := vars_wittNSMul

theorem vars_wittZSMul (m : ℤ) (n : ℕ) :
    (wittZSMul p m n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittZSMul_vars := vars_wittZSMul

theorem vars_wittPow (m : ℕ) (n : ℕ) : (wittPow p m n).vars ⊆ Finset.univ ×ˢ Finset.range (n + 1) :=
  vars_wittStructureInt _ _ _ |>.trans (Finset.product_subset_product_left (Finset.subset_univ _))

@[deprecated (since := "2026-12-10")]
alias wittPow_vars := vars_wittPow

end WittVector
