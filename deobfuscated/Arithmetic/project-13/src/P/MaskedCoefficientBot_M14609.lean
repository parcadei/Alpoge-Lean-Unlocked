import P.NumberFieldMeasureHypothesis_M21912
import P.ShiftFiltrationBound_M65033
import P.DistNormalizeLeOfZero_M88122

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace LocalVolume_2

theorem masked_coefficient_bot (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) : A.B.local_subspace_mass q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 q).local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero (A : MaskedCoefficientBounds) (q : Nat.Primes) {n : A.X q} (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at top
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 q).image_top_eq_power, top]
  exact mul_eq_zero_of_right _ hn

theorem eq_step_integral_of_vanishing (A : MaskedCoefficientBounds) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.exi_101 q).compact_chart_density_gluing n = 0) : (A.exi_101 q).b y n = ∫ c, A.B.local_subspace_mass q (y.step c) n := by
  simp only [(A.exi_101 q).coefficient_eq_step_integral y hy n hn, PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq]

theorem truncate_constant_filtration (A : MaskedCoefficientBounds) (a c : ℝ) (k : ℝ≥0) :
    number_field_zeta_condition.NumberFieldApproximationData.com_108 a k (Mri_100.const c : A.M.F) = Mri_100.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step, Mri_100.const_step, Mri_100.const_step, Mri_100.const_step]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem valuation_integrality_mono (A : MaskedCoefficientBounds) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 a k y).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have center : dist y (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)) = isi_100 y.exists_maximal_ideal_of_valuation := by
    have e := Mri_100.squared_distance_expansion hm y (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (matrix_norm_nonneg _) two_ne_zero).1 e
  calc isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 a k y).exists_maximal_ideal_of_valuation
      ≤ dist (number_field_zeta_condition.NumberFieldApproximationData.com_108 a k y) (Mri_100.const
          (max (min (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y) a) (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y + -(k : ℝ)))) :=
        Mri_100.valuation_bound_le_dist_const hm _ _
    _ = dist (number_field_zeta_condition.NumberFieldApproximationData.com_108 a k y) (number_field_zeta_condition.NumberFieldApproximationData.com_108 a k (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y) : A.M.F)) := by
        rw [truncate_constant_filtration]
    _ ≤ dist y (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)) := number_field_zeta_condition.NumberFieldApproximationData.comap_dist_le _ _
    _ = isi_100 y.exists_maximal_ideal_of_valuation := center

end LocalVolume_2

open LocalVolume_2 in
theorem prime_bound_of_finite_splitting (split : ArithmeticPrimeBounds.number_field_measure_condition_15) : arithmetic_prime_bound_1 := by
  intro A q n y R L a hn hfin outside_exceptional_primes hL
  have eventually_polynomial_condition : A.type_a_weight_parity_condition (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.sub_le_sub_of_step number_field_zeta_condition.NumberFieldApproximationData.comap_measure_bound
  have h_loc_19877 := split A y R outside_exceptional_primes a L (fun S => A.finrank_adjoin_le_card_of_galois_labels S) A.degree_bound_of_coordinates_mem A.degree_top_1
  have regroup_matrix_sum := split A y R outside_exceptional_primes a L (fun S => A.B.local_subspace_mass q S n) (masked_coefficient_bot A q n) (top_coeff_eq_zero_of_density_eq_zero A q hn)
  have h_mem_2247 : ∑ i ∈ Finset.Ioc a (a + L), A.finrank_adjoin_le_card_of_galois_labels (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.growth_filtration_nonpos (hfin.2 _)
  refine ⟨⟨eventually_polynomial_condition, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_bound a L outside_exceptional_primes, ?_⟩, valuation_integrality_mono A _ _ y, ?_, ?_⟩
  · simp only [MaskedCoefficientBounds.D]
    linarith
  · intro P
    ext1
    funext c
    rw [MaskedCoefficientBounds.map_to_residue_field_step, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step]
    split_ifs <;> rfl
  · obtain ⟨l, hl, exists_integral_tuple_of_valuation_bounds⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.projective_residue_value q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have h_loc_17874 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.projective_residue_value q n (y.step (j : ℝ))) _ exists_integral_tuple_of_valuation_bounds
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at h_loc_17874
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.projective_residue_value q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.finrank_adjoin_le_card_of_galois_labels (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.local_subspace_mass q (y.step (i : ℝ)) n := by
      simp only [MaskedCoefficientBounds.projective_residue_value, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.local_subspace_mass q (y.step c) n) =
        Real.log q * (∫ c, A.B.local_subspace_mass q ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.local_subspace_mass q (y.step (i : ℝ)) n := by
      rw [regroup_matrix_sum, mul_add]
    simp only [MaskedCoefficientBounds.prime_local_weight_1, MaskedCoefficientBounds.D]
    rw [eq_step_integral_of_vanishing A q eventually_polynomial_condition.1 hn, eq_step_integral_of_vanishing A q hfin.1 hn]
    linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
