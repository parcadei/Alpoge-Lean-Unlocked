import Mathlib

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

noncomputable section

variable {A : Type*} [AddCommGroup A]

def endomorphism_power (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def integral_differential_tensor_lattice (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (endomorphism_power σ n).range.addSubgroupOf (1 - σ).ker

def iterate_fixed_points (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (endomorphism_power σ n).ker ⧸ (1 - σ).range.addSubgroupOf (endomorphism_power σ n).ker

def endomorphism_coefficient (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (integral_differential_tensor_lattice σ n) : ℚ) / Nat.card (iterate_fixed_points σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (integral_differential_tensor_lattice σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (iterate_fixed_points σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def coordinate_endomorphism {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def to_additive_end {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def endomorphism_level_condition (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (integral_differential_tensor_lattice σ n) ∧ Finite (iterate_fixed_points σ n)

end

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
