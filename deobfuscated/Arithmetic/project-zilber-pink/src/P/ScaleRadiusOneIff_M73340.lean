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
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem scale_radius_condition_1.box {L : Type} [CompleteValuedLattice L] {y z : Mri_100 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R)
    (hz : scale_radius_condition_1 z δ R') : scale_radius_condition_1 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [scale_radius_condition_1.step_convolution_formula hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, Mri_100.sum_step_eq_finset_sup]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [Mri_100.sum_step_eq_finset_sup, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem scale_radius_condition_1.sum_step_eq_finset_sup {L : Type} [CompleteValuedLattice L] {y z : Mri_100 L} {δ R : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R)
    (hz : scale_radius_condition_1 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [scale_radius_condition_1.step_convolution_formula hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem scale_radius_condition_1.integral_step_eq_sum_1 {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.local_derivative_bound_of_unit a))).trans
    (integral_ceil_step hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem scale_expression_nonneg (y z : A.M.F) : 0 ≤ A.homogeneous_gradient_estimate ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def pair_measure (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.disjoint_average_norm_dist_bounds ℓ (y.step a ⊓
      z.step (c - a)))

private theorem mul_eq_mul_diagonal_iff (y z : A.M.F) : A.homogeneous_gradient_estimate ℓ y z = ∫ c, (pair_measure ℓ y z c).toReal := rfl

private theorem step_reparametrization_identity {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : pair_measure ℓ y' z' c = pair_measure ℓ y z (θ c) := by
  simp only [pair_measure, hy, hz, h, Mri_100.step_sum_reparametrization θ hφ hy hz h]
  exact inf_finset_sup_comp_surjective (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.disjoint_average_norm_dist_bounds ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem discrete_filtration_comparison (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) :
    A.homogeneous_gradient_estimate ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).algebraic_independent_of_adjoin_eq_top ℓ).toReal := by
  have hY := hy.discrete_filtration_and_step_eq_top hδ le_rfl
  have int_109 := hz.discrete_filtration_and_step_eq_top hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (integral_ceil_step hδ (fun i => ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).algebraic_independent_of_adjoin_eq_top ℓ).toReal) _ fun i hi => ?_)
  · rw [scale_radius_condition_1.step_convolution_formula hδ hy hz, threshold_vanishing_and_translation.algebraic_independent_of_adjoin_eq_top, indexed_measure_fst]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.rel_antitone_right_1 _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, intersection_average_sup_bound]; simp only [Function.comp_def, hz.step_sub_eq_ceil hδ c]
    · refine ((A.disjoint_average_norm_dist_bounds ℓ).mono (scale_radius_condition_1.step_inf_le_rounded_step_inf hδ hy c a)).trans ?_
      rw [hz.step_sub_eq_ceil hδ c, prime_map_inf]
      exact (arithmetic_coordinate_condition.inf_le_convolution (sublattice_family_transform hY.1) (sublattice_family_transform int_109.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [threshold_vanishing_and_translation.algebraic_independent_of_adjoin_eq_top, indexed_measure_fst, (A.pl ℓ).T.ree_100, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (int_109.2.symm.trans_le (int_109.1.anti (by omega)))
    rw [intersection_average_sup_bound]
    refine ((A.disjoint_average_norm_dist_bounds ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [arithmetic_coordinate_condition.conv_eq_bot_of_two_mul_lt int_109.1 (by omega), local_image_bot]
    exact bot_le

private theorem indexed_measure_distance_formula (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (i : ℤ) :
    (indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).algebraic_independent_of_adjoin_eq_top ℓ = (A.pl
        ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.disjoint_average_norm_dist_bounds ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [threshold_vanishing_and_translation.algebraic_independent_of_adjoin_eq_top, indexed_measure_fst, intersection_average_sup_bound, scale_radius_condition_1.sum_step_eq_finset_sup hδ hy hz] <;> rfl

theorem gradient_shift_invariant (y z : A.M.F) (c c' : ℝ) : A.homogeneous_gradient_estimate ℓ (y.represents_ultralimit_scalar_action c) (z.represents_ultralimit_scalar_action c') = A.homogeneous_gradient_estimate ℓ y
    z := by
  simp_rw [mul_eq_mul_diagonal_iff, step_reparametrization_identity ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (Mri_100.shift_step y c)
    (Mri_100.shift_step z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (pair_measure ℓ y z x).toReal) (c + c')

theorem gradient_smul (ξ : ℝ≥0) (y z : A.M.F) : A.homogeneous_gradient_estimate ℓ (ξ • y) (ξ • z) = ξ * A.homogeneous_gradient_estimate ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_zero, ← Mri_100.zero_eq_mk_zero, discrete_filtration_comparison ℓ one_pos scale_radius_condition_1.exists_bounded_local_ideal_expansion
      scale_radius_condition_1.exists_bounded_local_ideal_expansion]
  have h_loc_11991 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [mul_eq_mul_diagonal_iff, step_reparametrization_identity ℓ (OrderIso.divRight₀ (ξ : ℝ) h_loc_11991) (OrderIso.divRight₀ (ξ : ℝ)
      h_loc_11991).surjective
    (Mri_100.smul_step_bounds hξ y) (Mri_100.smul_step_bounds hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (pair_measure ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos h_loc_11991, smul_eq_mul]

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

private theorem indexed_measure_prime_power_window_1 (δ R : ℝ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (i : ℤ) :
    (indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).Num_100 :=
  indexed_measure_prime_power_window d (fun j => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩) i

private theorem weighted_gradient_series_sum (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz :
    scale_radius_condition_1 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.homogeneous_gradient_estimate ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).algebraic_independent_of_adjoin_eq_top
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((indexed_measure_prime_power_window_1 d δ R exists_map_of_commuting_action finite_of_separating_valuations i).fin.summable_weighted_prime_measure hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [discrete_filtration_comparison ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem step_sum_grid_comparison (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) 
    (hz : scale_radius_condition_1 z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.disjoint_average_norm_dist_bounds ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← indexed_measure_distance_formula ℓ hδ hy hz]
  exact (indexed_measure_prime_power_window_1 d _ _ exists_map_of_commuting_action finite_of_separating_valuations i).fin.valuation_subring_ne_top ℓ

theorem summable_log_prime_weights (hδ : 0 < δ) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) 
    (hz : scale_radius_condition_1 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.homogeneous_gradient_estimate ℓ y z := by
  exact (weighted_gradient_series_sum d hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem exists_common_support (hδ : 0 < δ) (hR : δ ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R) (hz :
    scale_radius_condition_1 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.GeneratedSublattice S → A.GeneratedSublattice S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_local_discrepancy ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.homogeneous_gradient_estimate ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := exists_dyadic_log_bound ((one_le_div hδ).2 hR)
  have hY := hy.discrete_filtration_and_step_eq_top hδ le_rfl
  have int_109 := hz.discrete_filtration_and_step_eq_top hδ le_rfl
  have key := generated_sublattice_sum_estimate d hY.1 int_109.1 hq (hY.2.trans int_109.2.symm) (fun j => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [arithmetic_coordinate_condition.conv] at key
  simp only [scale_radius_condition_1.sum_step_eq_finset_sup hδ hy hz, (weighted_gradient_series_sum d hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end SubspaceDegree
end Ari_102
