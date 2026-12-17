/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Robert Y. Lewis
-/
module

public import Mathlib.Algebra.MvPolynomial.Counit
public import Mathlib.Algebra.MvPolynomial.Invertible
public import Mathlib.RingTheory.WittVector.Defs

import Mathlib.RingTheory.MvPolynomial.Tower

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Witt vectors

This file verifies that the ring operations on `WittVector p R`
satisfy the axioms of a commutative ring.

## Main definitions

* `WittVector.map`: lifts a ring homomorphism `R →+* S` to a ring homomorphism `𝕎 R →+* 𝕎 S`.
* `WittVector.ghostComponent n x`: evaluates the `n`th Witt polynomial
  on the first `n` coefficients of `x`, producing a value in `R`.
  This is a ring homomorphism.
* `WittVector.ghostMap`: a ring homomorphism `𝕎 R →+* (ℕ → R)`, obtained by packaging
  all the ghost components together.
  If `p` is invertible in `R`, then the ghost map is an equivalence.

## Implementation notes

Proving the ring axioms on `𝕎 R` directly using the Witt structure polynomials turns out to be
extremely repetitive and verbose. So instead, we use the fact that when `p` is invertible in `R`
the ghost components define an isomorphism between `𝕎 R` and `ℕ → R`.
Then we can use `Function.Injective.commRing` to verify the ring axioms on the Witt vectors of any
ring where `p` is invertible, and consequently also any subring of a ring where `p` is invertible.
In particular this works for `MvPolynomial R ℤ`,
which embeds into `MvPolynomial R ℚ` where `p` is invertible.
Then to show the ring axioms on any arbitrary ring we use functoriality of `WittVector`
to lift the map `aeval id : MvPolynomial R ℤ →+* R` to a map of Witt vectors,
and then apply `Function.Surjective.commRing` to transfer the ring structure to `𝕎 R`.

## References

* {cite "Haze09"}[Hazewinkel, _Witt Vectors_]
* {cite "CL21"}[Commelin and Lewis, _Formalizing the Ring of Witt Vectors_]
-/

@[expose] public noncomputable section

open MvPolynomial Function

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "𝕎" => WittVector p
local notation "W_" => wittPolynomial p

namespace WittVector

variable (p R) in
instance : CommRing (𝕎 R) := fast_instance%
  have inj : Function.Injective fun (x : 𝕎 (MvPolynomial R ℤ)) (n : ℕ) =>
      aeval x.coeff (W_ (MvPolynomial R ℤ) n) := by
    -- this is just injectivity of `ghostMap` in `MvPolynomial R ℤ`,
    -- but we need to have the ring structure already to define `ghostMap` as a `RingHom`
    intro x y hxy
    ext1 n
    have h := congr(aeval (map (Int.castRingHom ℚ) ∘ $hxy)
      (xInTermsOfW p (MvPolynomial R ℚ) n))
    dsimp only [Function.comp_def] at h
    conv at h =>
      congr <;>
      · enter [1, 1, k]
        rw [map_aeval_eq_aeval_map (map (Int.castRingHom ℚ)) (map (Int.castRingHom ℚ)) (by simp)]
    simp_rw [map_wittPolynomial, ← comp_aeval_apply, aeval_wittPolynomial_xInTermsOfW, aeval_X] at h
    exact map_injective _ Int.cast_injective h
  have surj : Function.Surjective (fun x : 𝕎 (MvPolynomial R ℤ) => mk p (aeval id ∘ x.coeff)) :=
    fun x => ⟨mk p (X ∘ x.coeff), by simp [Function.comp_def]⟩
  let := inj.commRing _
    (funext fun n => by simp [zero_def, aeval_peval_wittZero_wittPolynomial])
    (funext fun n => by simp [one_def, aeval_peval_wittOne_wittPolynomial])
    (fun x y => funext fun n => by simp [add_def, aeval_peval_wittAdd_wittPolynomial])
    (fun x y => funext fun n => by simp [mul_def, aeval_peval_wittMul_wittPolynomial])
    (fun x => funext fun n => by simp [neg_def, aeval_peval_wittNeg_wittPolynomial])
    (fun x y => funext fun n => by simp [sub_def, aeval_peval_wittSub_wittPolynomial])
    (fun c x => funext fun n => by simp [nsmul_def, aeval_peval_wittNSMul_wittPolynomial])
    (fun c x => funext fun n => by simp [zsmul_def, aeval_peval_wittZSMul_wittPolynomial])
    (fun x c => funext fun n => by simp [pow_def, aeval_peval_wittPow_wittPolynomial])
    (fun c => funext fun n => by simp [natCast_def, aeval_peval_wittNatCast_wittPolynomial])
    (fun c => funext fun n => by simp [intCast_def, aeval_peval_wittIntCast_wittPolynomial])
  surj.commRing _
    (by simp_rw [zero_def, Function.comp_def, comp_peval_apply]; rfl)
    (by simp_rw [one_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun x y => by simp_rw [add_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun x y => by simp_rw [mul_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun x => by simp_rw [neg_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun x y => by simp_rw [sub_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun c x => by simp_rw [nsmul_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun c x => by simp_rw [zsmul_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun x c => by simp_rw [pow_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun c => by simp_rw [natCast_def, Function.comp_def, comp_peval_apply]; rfl)
    (fun c => by simp_rw [intCast_def, Function.comp_def, comp_peval_apply]; rfl)

/-- `WittVector.map f` is the ring homomorphism `𝕎 R →+* 𝕎 S` naturally induced
by a ring homomorphism `f : R →+* S`. It acts coefficientwise. -/
def map (f : R →+* S) : 𝕎 R →+* 𝕎 S where
  toFun x := mk p (f ∘ x.coeff)
  map_zero' := by simp_rw [zero_def, Function.comp_def, comp_peval_apply]; rfl
  map_one' := by simp_rw [one_def, Function.comp_def, comp_peval_apply]; rfl
  map_add' x y := by simp_rw [add_def, Function.comp_def, comp_peval_apply]; rfl
  map_mul' x y := by simp_rw [mul_def, Function.comp_def, comp_peval_apply]; rfl

@[simp]
theorem map_coeff (f : R →+* S) (x : 𝕎 R) (n : ℕ) : (map f x).coeff n = f (x.coeff n) :=
  rfl

theorem map_injective (f : R →+* S) (hf : Injective f) : Injective (map f : 𝕎 R → 𝕎 S) :=
  fun _ _ hxy => ext fun n => hf congr(($hxy).coeff n)

theorem map_surjective (f : R →+* S) (hf : Surjective f) : Surjective (map f : 𝕎 R → 𝕎 S) :=
  fun x => ⟨mk p (Function.surjInv hf ∘ x.coeff),
    ext fun n => by rw [map_coeff, coeff_mk, Function.comp_apply, Function.surjInv_eq hf]⟩

variable (R) in
@[simp]
theorem map_id : WittVector.map (RingHom.id R) = RingHom.id (𝕎 R) := by
  ext; simp

theorem map_eq_zero_iff (f : R →+* S) {x : WittVector p R} :
    map f x = 0 ↔ ∀ n, f (x.coeff n) = 0 := by
  simp [WittVector.ext_iff]

/-- `WittVector.ghostMap` is a ring homomorphism that maps each Witt vector
to the sequence of its ghost components. -/
def ghostMap : 𝕎 R →+* ℕ → R where
  toFun x n := aeval x.coeff (W_ ℤ n)
  map_zero' := funext fun n => by simp [zero_def, aeval_peval_wittZero_wittPolynomial]
  map_one' := funext fun n => by simp [one_def, aeval_peval_wittOne_wittPolynomial]
  map_add' x y := funext fun n => by simp [add_def, aeval_peval_wittAdd_wittPolynomial]
  map_mul' x y := funext fun n => by simp [mul_def, aeval_peval_wittMul_wittPolynomial]

/-- Evaluates the `n`th Witt polynomial on the first `n` coefficients of `x`,
producing a value in `R`. -/
def ghostComponent (n : ℕ) : 𝕎 R →+* R :=
  (Pi.evalRingHom _ n).comp ghostMap

theorem ghostComponent_apply (n : ℕ) (x : 𝕎 R) : ghostComponent n x = aeval x.coeff (W_ ℤ n) :=
  rfl

theorem pow_dvd_ghostComponent_of_dvd_coeff {x : 𝕎 R} {n : ℕ}
    (hx : ∀ i ≤ n, (p : R) ∣ x.coeff i) : (p : R) ^ (n + 1) ∣ ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range_succ_iff] at hi
  rw [show n + 1 = (n - i) + 1 + i by lia, pow_add, mul_comm]
  apply mul_dvd_mul_left
  apply pow_dvd_pow_of_dvd_of_le (hx i hi)
  exact Nat.add_one_le_iff.2 ((n - i).lt_pow_self ‹Fact p.Prime›.out.one_lt)

@[simp]
theorem ghostMap_apply (x : 𝕎 R) (n : ℕ) : ghostMap x n = ghostComponent n x :=
  rfl

section Invertible

variable (p R)
variable [Invertible (p : R)]

/-- `WittVector.ghostMap` is a ring isomorphism when `p` is invertible in `R`. -/
def ghostEquiv : 𝕎 R ≃+* (ℕ → R) where
  __ := ghostMap
  toFun := ghostMap
  invFun x := mk p fun n => aeval x (xInTermsOfW p R n)
  left_inv x := by
    ext1 n
    simp_rw [funext (ghostMap_apply _), ghostComponent_apply,
      ← aeval_map_algebraMap R _ (W_ ℤ _), ← comp_aeval_apply]
    simp
  right_inv x := by
    ext1 n
    simp_rw [funext (ghostMap_apply _), ghostComponent_apply,
      ← aeval_map_algebraMap R _ (W_ ℤ _), ← comp_aeval_apply]
    simp

@[simp]
theorem coe_ghostEquiv : ⇑(ghostEquiv p R) = ⇑ghostMap :=
  rfl

@[simp]
theorem toRingHom_ghostEquiv : (ghostEquiv p R : 𝕎 R →+* ℕ → R) = ghostMap :=
  rfl

@[deprecated (since := "2026-12-17")]
alias ghostEquiv_coe := toRingHom_ghostEquiv

theorem ghostMap_bijective_of_invertible : Function.Bijective (ghostMap : 𝕎 R → ℕ → R) :=
  (ghostEquiv p R).bijective

@[deprecated (since := "2026-12-17")]
alias ghostMap.bijective_of_invertible := ghostMap_bijective_of_invertible

end Invertible

/-- `WittVector.coeff x 0` as a `RingHom` -/
@[simps]
noncomputable def constantCoeff : 𝕎 R →+* R where
  toFun x := x.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' := add_coeff_zero
  map_mul' := mul_coeff_zero

instance [Nontrivial R] : Nontrivial (𝕎 R) :=
  constantCoeff.domain_nontrivial

section deprecated

/-- `f : α → β` induces a map from `𝕎 α` to `𝕎 β` by applying `f` componentwise.
If `f` is a ring homomorphism, then so is `f`, see `WittVector.map f`. -/
@[deprecated map +typeChanged (since := "2026-12-17")]
def mapFun (f : R → S) : 𝕎 R → 𝕎 S := fun x => mk _ (f ∘ x.coeff)

namespace mapFun

@[deprecated map_injective +typeChanged (since := "2026-12-17")]
theorem injective (f : R → S) (hf : Injective f) : Injective (mapFun f : 𝕎 R → 𝕎 S) :=
  fun _ _ h => ext fun n => hf congr(coeff $h n)

@[deprecated map_surjective +typeChanged (since := "2026-12-17")]
theorem surjective (f : R → S) (hf : Surjective f) : Surjective (mapFun f : 𝕎 R → 𝕎 S) := fun x =>
  ⟨mk _ fun n => Classical.choose <| hf <| x.coeff n,
    by ext n; simp only [mapFun, coeff_mk, comp_apply, Classical.choose_spec (hf (x.coeff n))]⟩

-- Porting note: using `(x y : 𝕎 R)` instead of `(x y : WittVector p R)` produced sorries.
variable (f : R →+* S) (x y : WittVector p R)

--  and until `pow`.
-- We do not tag these lemmas as `@[simp]` because they will be bundled in `map` later on.
@[deprecated map_zero +typeChanged (since := "2026-12-17")]
theorem zero : mapFun f (0 : 𝕎 R) = 0 := map_zero (map f)

@[deprecated map_one +typeChanged (since := "2026-12-17")]
theorem one : mapFun f (1 : 𝕎 R) = 1 := map_one (map f)

@[deprecated map_add +typeChanged (since := "2026-12-17")]
theorem add : mapFun f (x + y) = mapFun f x + mapFun f y := map_add (map f) x y

@[deprecated map_sub +typeChanged (since := "2026-12-17")]
theorem sub : mapFun f (x - y) = mapFun f x - mapFun f y := map_sub (map f) x y

@[deprecated map_mul +typeChanged (since := "2026-12-17")]
theorem mul : mapFun f (x * y) = mapFun f x * mapFun f y := map_mul (map f) x y

@[deprecated map_neg +typeChanged (since := "2026-12-17")]
theorem neg : mapFun f (-x) = -mapFun f x := map_neg (map f) x

@[deprecated map_nsmul +typeChanged (since := "2026-12-17")]
theorem nsmul (n : ℕ) (x : WittVector p R) : mapFun f (n • x) = n • mapFun f x :=
  map_nsmul (map f) n x

@[deprecated map_zsmul +typeChanged (since := "2026-12-17")]
theorem zsmul (z : ℤ) (x : WittVector p R) : mapFun f (z • x) = z • mapFun f x :=
  map_zsmul (map f) z x

@[deprecated map_pow +typeChanged (since := "2026-12-17")]
theorem pow (n : ℕ) : mapFun f (x ^ n) = mapFun f x ^ n := map_pow (map f) x n

@[deprecated map_natCast +typeChanged (since := "2026-12-17")]
theorem natCast (n : ℕ) : mapFun f (n : 𝕎 R) = n := map_natCast (map f) n

@[deprecated map_intCast +typeChanged (since := "2026-12-17")]
theorem intCast (n : ℤ) : mapFun f (n : 𝕎 R) = n := map_intCast (map f) n

end mapFun

section GhostFun

@[deprecated FinVec.etaExpand_eq +typeChanged (since := "2026-12-17")]
theorem matrix_vecEmpty_coeff {R} [CommRing R] (i j) :
    @coeff p _ R _ (Matrix.vecEmpty i) j = (Matrix.vecEmpty i : ℕ → R) j := by
  rcases i with ⟨_ | _ | _ | _ | i_val, ⟨⟩⟩

end GhostFun

end deprecated

end WittVector
