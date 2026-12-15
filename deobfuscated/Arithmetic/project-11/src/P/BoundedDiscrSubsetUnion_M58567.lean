import P.PrimeDegreeCondition_M47634
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
open NumberField Module CountingFields_1

namespace number_field_count_bound

def bounded_subfields (d D : ℕ) : Set Subfields_1 := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

theorem bounded_discr_subset_union (d : ℕ) (X : ℝ) :
    {K : Subfields_1 | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆
      ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, bounded_subfields d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end number_field_count_bound

open number_field_count_bound in
theorem number_field_finset_bound_6 : arithmetic_reduction_condition_2 := by
  intro C hC d g X hX
  set ε : ℝ := 1 / (g + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  have analytic_geometry : (0 : ℝ) ≤ C d g := Nat.cast_nonneg _
  have hsub := bounded_discr_subset_union d X
  have hfin : (⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, bounded_subfields d D).Finite :=
    (Finset.Icc 1 ⌊X⌋₊).finite_toSet.biUnion fun D hD => (hC d g D (Finset.mem_Icc.1 hD).1).1
  refine ⟨hfin.subset hsub, ?_⟩
  have hsum : ∀ D ∈ Finset.Icc 1 ⌊X⌋₊, ((bounded_subfields d D).ncard : ℝ) ≤ C d g * X ^ ε :=
      fun D hD => by
    have hDX : (D : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hD).2).trans
        (Nat.floor_le (by linarith))
    exact (hC d g D (Finset.mem_Icc.1 hD).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hDX hε) analytic_geometry)
  calc (({K : Subfields_1 | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}).ncard : ℝ)
      ≤ ((⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, bounded_subfields d D).ncard : ℝ) :=
        Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)
    _ ≤ ∑ D ∈ Finset.Icc 1 ⌊X⌋₊, ((bounded_subfields d D).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ h_arg_13812 ∈ Finset.Icc 1 ⌊X⌋₊, (C d g : ℝ) * X ^ ε := Finset.sum_le_sum hsum
    _ = (⌊X⌋₊ : ℝ) * (C d g * X ^ ε) := by simp
    _ ≤ X * (C d g * X ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (mul_nonneg analytic_geometry (by positivity))
    _ = C d g * X ^ (1 + ε) := by rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
