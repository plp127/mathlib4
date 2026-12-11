/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Robert Y. Lewis, Aaron Liu
-/
module

public import Mathlib.RingTheory.WittVector.StructurePolynomial

/-!
# Witt vectors

In this file we define the type of `p`-typical Witt vectors and ring operations on it.
The ring axioms are verified in `Mathlib/RingTheory/WittVector/Basic.lean`.

For the special case `R = ZMod p`, the Witt vector ring `WittVector p R` is isomorphic to the
`p`-adic integers `ℤ_[p]`. Many properties of `ℤ_[p]` generealize to Witt vectors.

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
Though `p` may not be invertible in `R`, this is not an issue, as the `p` in the denominator
can be made to cancel by expanding out `(a0 + b0)^p`, then after subtracting out the
`a0^p` and `b0^p` terms all the remaining terms have binomial coefficients divisible by `p`.

In general, solving for the `n`th component of the sum of two Witt vectors
involves an equation of the form
`c0 ^ p ^ n + p * c1 ^ p ^ (n-1) + ... + p^n * cn =
a0 ^ p ^ n + p * a1 ^ p ^ (n-1) + ... + p^n * an +
b0 ^ p ^ n + p * b1 ^ p ^ (n-1) + ... + p^n * bn`,
and solving for the components of other ring operations involve similar looking equations.
Fortunately, it turns out these equations always have solutions with integer coefficients,
and this is proved in `Mathlib.RingTheory.WittVector.StructurePolynomial`.
We use this result to define several families of polynomials indexed by the natural numbers,
the `n`th polynomial in a family giving the `n`th component of the Witt vector which is
the output of a ring operation in terms of the arguments to that operation:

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

These polynomials are then used to define the ring operations on `WittVector`.

## Main definitions

* `WittVector p R`: the type of `p`-typical Witt vectors with coefficients in `R`.
* `WittVector.coeff x n`: projects the `n`th value of the Witt vector `x`.

## References

* [Hazewinkel, *Witt Vectors*][Haze09]
* [Commelin and Lewis, *Formalizing the Ring of Witt Vectors*][CL21]
-/

@[expose] public section

noncomputable section

/--
`WittVector p R` is the ring of `p`-typical Witt vectors over the commutative ring `R`,
where `p` is a prime number.

If `p` is invertible in `R`, this ring is isomorphic to `ℕ → R` (the product of `ℕ` copies of `R`).
If `R` is a ring of characteristic `p`, then `WittVector p R` is a ring of characteristic `0`.
The canonical example is `WittVector p (ZMod p)`,
which is isomorphic to the `p`-adic integers `ℤ_[p]`.
-/
structure WittVector (p : ℕ) [Fact p.Prime] (R : Type*) where
  /-- Construct a Witt vector `mk p x : 𝕎 R` from a sequence `x` of elements of `R`. -/
  mk (p) ::
  /--
  `x.coeff n` is the `n`th coefficient of the Witt vector `x`.

  This concept does not have a standard name in the literature.
  -/
  coeff : ℕ → R

/-- Construct a Witt vector `mk' x : 𝕎 R` from a sequence `x` of elements of `R`. -/
@[deprecated WittVector.mk (since := "2026-09-03")]
def WittVector.mk' {p : ℕ} [Fact p.Prime] {R : Type*} (coeff : ℕ → R) : WittVector p R :=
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

variable {R : Type*}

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

/-- These instances are not needed for the rest of the development,
but it is interesting to establish early on that `WittVector p` is a lawful functor. -/
instance : Functor (WittVector p) where
  map f v := mk p (f ∘ v.coeff)
  mapConst a _ := mk p fun _ => a

instance : LawfulFunctor (WittVector p) where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

variable [CommRing R]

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

/-- An auxiliary definition used in `WittVector.eval`.
Evaluates a polynomial whose variables come from the disjoint union of `k` copies of `ℕ`,
with a curried evaluation `x`.
This can be defined more generally but we use only a specific instance here. -/
@[deprecated "write out `aeval (Function.uncurry x) φ` explicitly" (since := "2026-12-10")]
def peval {k : ℕ} (φ : MvPolynomial (Fin k × ℕ) ℤ) (x : Fin k → ℕ → R) : R :=
  aeval (Function.uncurry x) φ

/--
Let `φ` be a family of polynomials, indexed by natural numbers, whose variables come from the
disjoint union of `k` copies of `ℕ`, and let `xᵢ` be a Witt vector for `0 ≤ i < k`.

`eval φ x` evaluates `φ` mapping the variable `X_(i, n)` to the `n`th coefficient of `xᵢ`.

Instantiating `φ` with certain polynomials defined in
`Mathlib/RingTheory/WittVector/StructurePolynomial.lean` establishes the
ring operations on `𝕎 R`. For example, `WittVector.wittAdd` is such a `φ` with `k = 2`;
evaluating this at `(x₀, x₁)` gives us the sum of two Witt vectors `x₀ + x₁`.
-/
def eval {k : ℕ} (φ : ℕ → MvPolynomial (Fin k × ℕ) ℤ) (x : Fin k → 𝕎 R) : 𝕎 R :=
  mk p fun n => aeval (fun p => (x p.1).coeff p.2) (φ n)

instance : Zero (𝕎 R) :=
  ⟨eval (wittZero p) ![]⟩

instance : One (𝕎 R) :=
  ⟨eval (wittOne p) ![]⟩

instance : Add (𝕎 R) :=
  ⟨fun x y => eval (wittAdd p) ![x, y]⟩

instance : Sub (𝕎 R) :=
  ⟨fun x y => eval (wittSub p) ![x, y]⟩

instance : NSMul (𝕎 R) :=
  ⟨fun n x => eval (wittNSMul p n) ![x]⟩

instance : ZSMul (𝕎 R) :=
  ⟨fun n x => eval (wittZSMul p n) ![x]⟩

instance : Mul (𝕎 R) :=
  ⟨fun x y => eval (wittMul p) ![x, y]⟩

instance : Neg (𝕎 R) :=
  ⟨fun x => eval (wittNeg p) ![x]⟩

instance : Pow (𝕎 R) ℕ :=
  ⟨fun x n => eval (wittPow p n) ![x]⟩

instance : NatCast (𝕎 R) :=
  ⟨fun n => eval (wittNatCast p n) ![]⟩

instance : IntCast (𝕎 R) :=
  ⟨fun n => eval (wittIntCast p n) ![]⟩


/-- Evaluating `wittZero` computes the zero of Witt vectors.
See `eval_wittZero'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittZero (x : Fin 0 → 𝕎 R) : eval (wittZero p) x = 0 :=
  congrArg (eval (wittZero p)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittZero` computes the zero of Witt vectors.
See `eval_wittZero` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittZero' : eval (wittZero p) ![] = (0 : 𝕎 R) := rfl

/-- Evaluating `wittOne` computes the one of Witt vectors.
See `eval_wittOne'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittOne (x : Fin 0 → 𝕎 R) : eval (wittOne p) x = 1 :=
  congrArg (eval (wittOne p)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittOne` computes the one of Witt vectors.
See `eval_wittOne` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittOne' : eval (wittOne p) ![] = (1 : 𝕎 R) := rfl

/-- Evaluating `wittAdd` computes the sum of two Witt vectors.
See `eval_wittAdd'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittAdd (x : Fin 2 → 𝕎 R) : eval (wittAdd p) x = x 0 + x 1 :=
  congrArg (eval (wittAdd p)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittAdd` computes the sum of two Witt vectors.
See `eval_wittAdd` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittAdd' (x y : 𝕎 R) : eval (wittAdd p) ![x, y] = x + y := rfl

/-- Evaluating `wittSub` computes the difference of two Witt vectors.
See `eval_wittSub'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittSub (x : Fin 2 → 𝕎 R) : eval (wittSub p) x = x 0 - x 1 :=
  congrArg (eval (wittSub p)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittSub` computes the difference of two Witt vectors.
See `eval_wittSub` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittSub' (x y : 𝕎 R) : eval (wittSub p) ![x, y] = x - y := rfl

/-- Evaluating `wittNSMul` computes the nsmul of Witt vectors.
See `eval_wittNSMul'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittNSMul (n : ℕ) (x : Fin 1 → 𝕎 R) : eval (wittNSMul p n) x = n • x 0 :=
  congrArg (eval (wittNSMul p n)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittNSMul` computes the nsmul of Witt vectors.
See `eval_wittNSMul` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittNSMul' (n : ℕ) (x : 𝕎 R) : eval (wittNSMul p n) ![x] = n • x := rfl

/-- Evaluating `wittZSMul` computes the zsmul of Witt vectors.
See `eval_wittZSMul'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittZSMul (n : ℤ) (x : Fin 1 → 𝕎 R) : eval (wittZSMul p n) x = n • x 0 :=
  congrArg (eval (wittZSMul p n)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittZSMul` computes the zsmul of Witt vectors.
See `eval_wittZSMul` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittZSMul' (n : ℤ) (x : 𝕎 R) : eval (wittZSMul p n) ![x] = n • x := rfl

/-- Evaluating `wittMul` computes the product of two Witt vectors.
See `eval_wittMul'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittMul (x : Fin 2 → 𝕎 R) : eval (wittMul p) x = x 0 * x 1 :=
  congrArg (eval (wittMul p)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittMul` computes the product of two Witt vectors.
See `eval_wittMul` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittMul' (x y : 𝕎 R) : eval (wittMul p) ![x, y] = x * y := rfl

/-- Evaluating `wittNeg` computes the negation of Witt vectors.
See `eval_wittNeg'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittNeg (x : Fin 1 → 𝕎 R) : eval (wittNeg p) x = -x 0 :=
  congrArg (eval (wittNeg p)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittNeg` computes the negation of Witt vectors.
See `eval_wittNeg` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittNeg' (x : 𝕎 R) : eval (wittNeg p) ![x] = -x := rfl

/-- Evaluating `wittPow` computes the exponentiation of Witt vectors.
See `eval_wittPow'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittPow (n : ℕ) (x : Fin 1 → 𝕎 R) : eval (wittPow p n) x = x 0 ^ n :=
  congrArg (eval (wittPow p n)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittPow` computes the exponentiation of Witt vectors.
See `eval_wittPow` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittPow' (n : ℕ) (x : 𝕎 R) : eval (wittPow p n) ![x] = x ^ n := rfl

/-- Evaluating `wittNatCast` computes the natural numbers in Witt vectors.
See `eval_wittNatCast'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittNatCast (n : ℕ) (x : Fin 0 → 𝕎 R) : eval (wittNatCast p n) x = n :=
  congrArg (eval (wittNatCast p n)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittNatCast` computes the natural numbers in Witt vectors.
See `eval_wittNatCast` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittNatCast' (n : ℕ) : eval (wittNatCast p n) ![] = (n : 𝕎 R) := rfl

/-- Evaluating `wittIntCast` computes the integers in Witt vectors.
See `eval_wittIntCast'` for a version more convenient for rewriting in the reverse direction. -/
theorem eval_wittIntCast (n : ℤ) (x : Fin 0 → 𝕎 R) : eval (wittIntCast p n) x = n :=
  congrArg (eval (wittIntCast p n)) (FinVec.etaExpand_eq x).symm

/-- Evaluating `wittIntCast` computes the integers in Witt vectors.
See `eval_wittIntCast` for a version more convenient for rewriting in the forward direction. -/
theorem eval_wittIntCast' (n : ℤ) : eval (wittIntCast p n) ![] = (n : 𝕎 R) := rfl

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
  simp [wittAdd, map_intCastRingHom_rat_wittStructureInt]

@[simp]
theorem wittSub_zero : wittSub p 0 = X (0, 0) - X (1, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittSub, map_intCastRingHom_rat_wittStructureInt]

@[simp]
theorem wittMul_zero : wittMul p 0 = X (0, 0) * X (1, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittMul, map_intCastRingHom_rat_wittStructureInt]

@[simp]
theorem wittNeg_zero : wittNeg p 0 = -X (0, 0) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [wittNeg, map_intCastRingHom_rat_wittStructureInt]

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
  simp [← eval_wittZero', eval]

@[simp]
theorem one_coeff_zero : (1 : 𝕎 R).coeff 0 = 1 := by
  simp [← eval_wittOne', eval]

@[simp]
theorem one_coeff_eq_of_pos (n : ℕ) (hn : 0 < n) : coeff (1 : 𝕎 R) n = 0 := by
  simp [← eval_wittOne', eval, hn]

variable {p R}

@[simp]
theorem v2_coeff {p' R'} [Fact p'.Prime] (x y : WittVector p' R') (i : Fin 2) :
    (![x, y] i).coeff = ![x.coeff, y.coeff] i := by fin_cases i <;> simp

@[deprecated eval_wittAdd +typeChanged (since := "2026-12-10")]
theorem add_coeff (x y : 𝕎 R) (n : ℕ) :
    (x + y).coeff n = peval (wittAdd p n) ![x.coeff, y.coeff] := by
  simp [(· + ·), Add.add, eval, peval, Function.uncurry_def]

@[deprecated eval_wittSub +typeChanged (since := "2026-12-10")]
theorem sub_coeff (x y : 𝕎 R) (n : ℕ) :
    (x - y).coeff n = peval (wittSub p n) ![x.coeff, y.coeff] := by
  simp [(· - ·), Sub.sub, eval, peval, Function.uncurry_def]

@[deprecated eval_wittMul +typeChanged (since := "2026-12-10")]
theorem mul_coeff (x y : 𝕎 R) (n : ℕ) :
    (x * y).coeff n = peval (wittMul p n) ![x.coeff, y.coeff] := by
  simp [(· * ·), Mul.mul, eval, peval, Function.uncurry_def]

@[deprecated eval_wittNeg +typeChanged (since := "2026-12-10")]
theorem neg_coeff (x : 𝕎 R) (n : ℕ) : (-x).coeff n = peval (wittNeg p n) ![x.coeff] := by
  simp [Neg.neg, eval, peval, Function.uncurry_def, Matrix.cons_fin_one]

@[deprecated eval_wittNSMul +typeChanged (since := "2026-12-10")]
theorem nsmul_coeff (m : ℕ) (x : 𝕎 R) (n : ℕ) :
    (m • x).coeff n = peval (wittNSMul p m n) ![x.coeff] := by
  simp [(· • ·), SMul.smul, NSMul.nsmul, eval, peval, Function.uncurry_def, Matrix.cons_fin_one]

@[deprecated eval_wittZSMul +typeChanged (since := "2026-12-10")]
theorem zsmul_coeff (m : ℤ) (x : 𝕎 R) (n : ℕ) :
    (m • x).coeff n = peval (wittZSMul p m n) ![x.coeff] := by
  simp [(· • ·), SMul.smul, ZSMul.zsmul, eval, peval, Function.uncurry_def, Matrix.cons_fin_one]

@[deprecated eval_wittPow +typeChanged (since := "2026-12-10")]
theorem pow_coeff (m : ℕ) (x : 𝕎 R) (n : ℕ) :
    (x ^ m).coeff n = peval (wittPow p m n) ![x.coeff] := by
  simp [(· ^ ·), Pow.pow, eval, peval, Function.uncurry_def, Matrix.cons_fin_one]

theorem add_coeff_zero (x y : 𝕎 R) : (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  simp [← eval_wittAdd', eval]

theorem mul_coeff_zero (x y : 𝕎 R) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  simp [← eval_wittMul', eval]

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
