import P.UnimodularTupleDegreeLowerBound_M06702

open MeasureTheory
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace number_field_prime_decomposition_condition

theorem mem_unit_interval_iff_ceil_eq (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem step_rank_zero_outside {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hl : weighted_atlas_transform.is_bounded_integral_filtration y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.finrank_adjoin_le_card_of_galois_labels (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, MaskedCoefficientBounds.degree_top_1]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, MaskedCoefficientBounds.degree_bound_of_coordinates_mem]

theorem step_rank_eq_indicator_sum {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hl : weighted_atlas_transform.is_bounded_integral_filtration y R) (a : ℝ) :
    A.finrank_adjoin_le_card_of_galois_labels (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.finrank_adjoin_le_card_of_galois_labels (y.step i)) a := by
  simp only [Set.indicator_apply, mem_unit_interval_iff_ceil_eq, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact step_rank_zero_outside hl h

theorem integral_unit_interval_indicator (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end number_field_prime_decomposition_condition

theorem prime_decomposition_1 : number_field_prime_decomposition_condition := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.finrank_adjoin_le_card_of_galois_labels (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [MaskedCoefficientBounds.D, funext (number_field_prime_decomposition_condition.step_rank_eq_indicator_sum hl), integral_finsetSum _ hint]
  simp only [number_field_prime_decomposition_condition.integral_unit_interval_indicator]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
