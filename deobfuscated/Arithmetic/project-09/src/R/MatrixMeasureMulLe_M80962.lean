import Mathlib
import R.IterateIdealSucc_M70167
import R.OpenLePreimageTop_M26590

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def ideal_sheaf_order_condition (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, iterate_ideal_sheaf_1 k p i I ^ m ≤ I ^ (m - i)

theorem ideal_order_condition_iff_power_bounds (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_order_condition k p I m ↔ ∀ i < m, iterate_ideal_sheaf_1 k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem ideal_sheaf_order_condition.pow_le_span_bounded_monomials {I : X.IdealSheafData} {m : ℕ} (h : ideal_sheaf_order_condition k p I m)
    {i : ℕ} (hi : i < m) : iterate_ideal_sheaf_1 k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem order_condition_of_iterate_pow_le {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, iterate_ideal_sheaf_1 k p i I ^ m ≤ I ^ (m - i)) : ideal_sheaf_order_condition k p I m :=
  h

theorem ideal_order_condition_one (I : X.IdealSheafData) : ideal_sheaf_order_condition k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : iterate_ideal_sheaf_1 k p 0 I = I := iterate_absolute_ideal_sheaf_zero k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem ideal_sheaf_order_condition_zero (I : X.IdealSheafData) : ideal_sheaf_order_condition k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def ideal_sheaf_transform (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  iterate_ideal_sheaf_1 k p (m - 1) I

@[simp] theorem ideal_transform_eq_iterate (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_transform k p I m = iterate_ideal_sheaf_1 k p (m - 1) I :=
  rfl

theorem ideal_sheaf_transform_one (I : X.IdealSheafData) : ideal_sheaf_transform k p I 1 = I :=
  rfl

theorem ideal_sheaf_transform_sections (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (ideal_sheaf_transform k p I m).ideal U =
      @iterate_ideal_operation k _ _ _ (sections_algebra k p U.1) (m - 1) (I.ideal U) :=
  iterate_ideal_sheaf_apply k p (m - 1) I U

theorem ideal_sheaf_transform_mono {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    ideal_sheaf_transform k p I m ≤ ideal_sheaf_transform k p J m :=
  iterate_ideal_sheaf_mono_1 k p (m - 1) h

theorem le_ideal_sheaf_transform (I : X.IdealSheafData) (m : ℕ) : I ≤ ideal_sheaf_transform k p I m :=
  le_iterated_differential_ideal k p (m - 1) I

def ideal_multiplicity_condition (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ideal_sheaf_transform k p I m * relative_differential_ideal k p I ≤ I

theorem transform_condition_iff_mul_le (I : X.IdealSheafData) (m : ℕ) :
    ideal_multiplicity_condition k p I m ↔ ideal_sheaf_transform k p I m * relative_differential_ideal k p I ≤ I :=
  Iff.rfl

theorem ideal_multiplicity_condition.mat_101 {I : X.IdealSheafData} {m : ℕ}
    (h : ideal_multiplicity_condition k p I m) : ideal_sheaf_transform k p I m * relative_differential_ideal k p I ≤ I :=
  h

theorem ideal_invariant_of_transform_mul_le {I : X.IdealSheafData} {m : ℕ}
    (h : ideal_sheaf_transform k p I m * relative_differential_ideal k p I ≤ I) : ideal_multiplicity_condition k p I m :=
  h

end SchemeGeometry_7
