import P.IterateGrowthBounds_M33989
import P.ExistsQuarticDuplicationMatrix_M61875
set_option autoImplicit false

namespace UniformPoints_1.UniformPointSpecialization.W
open UniformPoints_1.W ChevalleyThm.MvPolynomialC

theorem derivation_finset_prod (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : has_normalized_inverse_data 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ has_normalized_inverse_data 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.measure_singleton_eq_zero, .measure_singleton_eq_zero⟩
  | succ i ih =>
    have a : has_normalized_inverse_data 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.measure_singleton_eq_zero h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : UniformPoints_1.W.siegel_family_number_field_valuation_condition := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => UniformPoints_1.ComputableDegreeBounds.prime_specialization_of_uniformizer hN X L ξ a b c h ha hb⟩
  have a : has_normalized_inverse_data (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := has_normalized_inverse_data.add (j := 3) (.resolution_step_of_smooth (j := 2) (.pow (j := 1) (.resolution_step_of_smooth (j := 0) .measure_singleton_eq_zero) .measure_singleton_eq_zero)) (.resolution_step_of_smooth (j := 2) .measure_singleton_eq_zero)
  have b : has_normalized_inverse_data (6 + 1) 4 σ (4 * (σ + 1)) := has_normalized_inverse_data.mul (j := 3) (.exists_exponential_counting_parameters (j := 2)) (.resolution_step_of_smooth (j := 2) .measure_singleton_eq_zero)
  have c := has_normalized_inverse_data.iterated_finite_family_bound (derivation_finset_prod ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (has_normalized_inverse_data.mul (j := 6) (.resolution_step_of_smooth (j := 5) .measure_singleton_eq_zero) c).mono
end UniformPoints_1.UniformPointSpecialization.W
