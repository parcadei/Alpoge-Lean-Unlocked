module

public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.DifferentialEliminationBound_M15486
import P.ExistsBoundedLocalIdealExpansion_M07929
import P.AlgebraicIndependentOfAdjoinEqTop_M33949
import P.Core_M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem scale_radius_one_iff {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F} {R : ℕ} :
    scale_radius_condition_1 y 1 R ↔ weighted_atlas_transform.is_bounded_integral_filtration y R := by
  simp only [scale_radius_condition_1, weighted_atlas_transform.is_bounded_integral_filtration, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem scale_radius_condition_1.box {L : Type} [CompleteValuedLattice L] {y z : Mri_100 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R') :
    scale_radius_condition_1 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.step_convolution_formula hδ hz, hy.step_convolution_formula hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [Mri_100.sum_step_eq_finset_sup]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [Mri_100.sum_step_eq_finset_sup]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem scale_radius_condition_1.sum_step_eq_finset_sup {L : Type} [CompleteValuedLattice L] {y z : Mri_100 L} {δ R : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.step_convolution_formula hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, arithmetic_coordinate_condition.conv]
theorem scale_radius_condition_1.integral_step_eq_sum_1 {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.discrete_filtration_and_step_eq_top hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integral_ceil_step hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.local_derivative_bound_of_unit]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem scale_expression_nonneg (y z : A.M.F) : 0 ≤ A.homogeneous_gradient_estimate ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def pair_measure (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.disjoint_average_norm_dist_bounds ℓ (y.step a ⊓ z.step (c - a)))

private theorem mul_eq_mul_diagonal_iff (y z : A.M.F) : A.homogeneous_gradient_estimate ℓ y z = ∫ c, (pair_measure ℓ y z c).toReal := rfl

private theorem step_reparametrization_identity {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : pair_measure ℓ y' z' c = pair_measure ℓ y z (θ c) := by
  simp only [pair_measure, Mri_100.step_sum_reparametrization θ hφ hy hz h, hy, hz, h]
  exact inf_finset_sup_comp_surjective _ (fun a => A.disjoint_average_norm_dist_bounds ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem indexed_measure_ceil_formula (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (c : ℝ) : pair_measure ℓ y z c =
    (indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).algebraic_independent_of_adjoin_eq_top ℓ := by
  classical
  rw [pair_measure, threshold_vanishing_and_translation.algebraic_independent_of_adjoin_eq_top, indexed_measure_fst, ← hy.step_convolution_formula hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.rel_antitone_right_1 _ (Finset.sup_le fun a _ => ?_))
  · simp only [intersection_average_sup_bound, Finset.sup_image, Function.comp_def, hz.step_sub_eq_ceil hδ, le_refl]
  · refine ((A.disjoint_average_norm_dist_bounds ℓ).mono (hy.step_inf_le_rounded_step_inf hδ c a)).trans ?_
    rw [hz.step_sub_eq_ceil hδ, prime_map_inf]
    exact (arithmetic_coordinate_condition.inf_le_convolution (sublattice_family_transform (hy.discrete_filtration_and_step_eq_top hδ le_rfl).1) (sublattice_family_transform (hz.discrete_filtration_and_step_eq_top hδ le_rfl).1).anti _ _).2 ℓ

private theorem discrete_filtration_comparison (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) :
    A.homogeneous_gradient_estimate ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).algebraic_independent_of_adjoin_eq_top ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.discrete_filtration_and_step_eq_top hδ le_rfl
  obtain ⟨int_109, hz'⟩ := hz.discrete_filtration_and_step_eq_top hδ le_rfl
  simp only [mul_eq_mul_diagonal_iff, indexed_measure_ceil_formula ℓ hδ hy hz]
  refine integral_ceil_step hδ (fun i => ((indexed_subobject_measure _ _ _ i).algebraic_independent_of_adjoin_eq_top ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.ree_100 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((arithmetic_coordinate_condition.inf_le_convolution (sublattice_family_transform hY) (sublattice_family_transform int_109).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.disjoint_average_norm_dist_bounds ℓ).mono (le_top.trans hy'.ge))
      ((A.disjoint_average_norm_dist_bounds ℓ).mono (le_top.trans (hz'.ge.trans (int_109.anti (by omega)))))
  · rw [indexed_measure_fst, arithmetic_coordinate_condition.conv_eq_bot_of_two_mul_lt int_109 (not_le.1 h), local_image_bot]
    exact bot_le

private theorem indexed_measure_distance_formula (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (i : ℤ) :
    (indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).algebraic_independent_of_adjoin_eq_top ℓ =
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.disjoint_average_norm_dist_bounds ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [threshold_vanishing_and_translation.algebraic_independent_of_adjoin_eq_top, indexed_measure_fst, intersection_average_sup_bound, hy.sum_step_eq_finset_sup hδ hz, arithmetic_coordinate_condition.conv]

theorem gradient_shift_invariant (y z : A.M.F) (c c' : ℝ) : A.homogeneous_gradient_estimate ℓ (y.represents_ultralimit_scalar_action c) (z.represents_ultralimit_scalar_action c') = A.homogeneous_gradient_estimate ℓ y z := by
  have h := step_reparametrization_identity ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.shift_step c) (z.shift_step c') fun a b => by simp; ring
  simp only [mul_eq_mul_diagonal_iff, h]
  exact integral_sub_right_eq_self (fun a => (pair_measure ℓ y z a).toReal) (c + c')

theorem gradient_smul (ξ : ℝ≥0) (y z : A.M.F) : A.homogeneous_gradient_estimate ℓ (ξ • y) (ξ • z) = ξ * A.homogeneous_gradient_estimate ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', MetricCone.zero_smul', discrete_filtration_comparison ℓ one_pos scale_radius_condition_1.exists_bounded_local_ideal_expansion scale_radius_condition_1.exists_bounded_local_ideal_expansion]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := step_reparametrization_identity ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (Mri_100.smul_step_bounds hξ y) (Mri_100.smul_step_bounds hξ z) fun a b => sub_div a b _
  simp only [mul_eq_mul_diagonal_iff, h]
  exact (Measure.integral_comp_div (fun a => (pair_measure ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

theorem step_average_lattice_relation (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) :
    A.homogeneous_gradient_estimate ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.disjoint_average_norm_dist_bounds ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [discrete_filtration_comparison ℓ hδ hy hz, indexed_measure_distance_formula ℓ hδ hy hz]
end DenseRationalPlaceSystem

namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F} {δ R : ℝ}
include d
open DenseRationalPlaceSystem

private theorem indexed_measure_prime_power_window_1 (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (i : ℤ) :
    (indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).Num_100 :=
  indexed_measure_prime_power_window d (fun _ => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩) i

private theorem weighted_gradient_series_sum (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.homogeneous_gradient_estimate ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).algebraic_independent_of_adjoin_eq_top ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.indexed_measure_prime_power_window_1 exists_map_of_commuting_action finite_of_separating_valuations i).fin.summable_weighted_prime_measure hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [discrete_filtration_comparison ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem step_sum_grid_comparison (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.disjoint_average_norm_dist_bounds ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  indexed_measure_distance_formula ℓ hδ hy hz i ▸ (d.indexed_measure_prime_power_window_1 exists_map_of_commuting_action finite_of_separating_valuations i).fin.valuation_subring_ne_top ℓ
theorem summable_log_prime_weights (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.homogeneous_gradient_estimate ℓ y z :=
  (d.weighted_gradient_series_sum hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem exists_common_support (hδ : 0 < δ) (hR : δ ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.GeneratedSublattice S → A.GeneratedSublattice S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_local_discrepancy ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.homogeneous_gradient_estimate ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.discrete_filtration_and_step_eq_top hδ le_rfl
  obtain ⟨int_109, hz'⟩ := hz.discrete_filtration_and_step_eq_top hδ le_rfl
  obtain ⟨q, hq, h_loc_18314⟩ := exists_dyadic_log_bound ((one_le_div hδ).2 hR)
  have h_exists_73 := generated_sublattice_sum_estimate d hY int_109 hq (hy'.trans hz'.symm) (fun _ => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩) χ h₀ hw hχ
  have exists_homogeneous_specialization : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left h_exists_73 hδ.le
  simp only [(d.weighted_gradient_series_sum hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz hw).tsum_eq, hy.sum_step_eq_finset_sup hδ hz]
  simp only [arithmetic_coordinate_condition.conv, mul_sub, mul_add] at this
  linarith

end SubspaceDegree
end Ari_102
