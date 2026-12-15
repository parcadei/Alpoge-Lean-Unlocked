module

public import P.TendstoCenteredValueLog_M64399
import P.ExistsBoundedIndexSpanningFamily_M49599
import P.PairingSingletonEqIntegral_M11882
import P.DistApproximationLe_M84951
import P.BoundedParameterSetOfLoc_M68071
import P.DataReindexShift_M26028
import P.ExistsFiniteMeasureRepresentation_M48627

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.PrimeIntegrals_4
export _root_.Ari_102.number_field_zeta_condition.PrimeIntegrals_4 (dist_approximation_le_1)
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition.PrimeIntegrals_4
namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
export _root_.Ari_102.number_field_zeta_condition (three_point_pairing_identity)
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (entropy_nonneg prime_power_shift_estimate finite_fiber_map_eq_modification finite_modification_basepoint_independent pairing_eq_entropy_of_observable transcendental_submodule_condition)
export _root_.Ari_102.PrimeLocalAnalysis (valuation_measure_eq_gaussian)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open MetricCone

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (hM : M.paired_integrals_eq_diagonal = 1)

private theorem projective_minor_eq {a b : OnePoint K} (h : a ≠ b) :
    weighted_atlas_transform.projective_point_matrix a 0 0 * weighted_atlas_transform.projective_point_matrix b 0 1 ≠ weighted_atlas_transform.projective_point_matrix a 0 1 * weighted_atlas_transform.projective_point_matrix b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  all_goals first
    | exact absurd rfl h
    | (simp [weighted_atlas_transform.projective_point_matrix]; done)
    | (intro e; apply h; simp_all [weighted_atlas_transform.projective_point_matrix])

private def tra_117 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) (ρ v)) : weighted_atlas_transform.Data_1 M k where
  g v := weighted_atlas_transform.projective_point_matrix (N v)
  det v := by rw [weighted_atlas_transform.det_projective_point_matrix]; exact one_ne_zero
  exists_uniform_weight_relation _ _ h := projective_minor_eq (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem injective_of_projective_separation (D : weighted_atlas_transform.Data_1 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • weighted_atlas_transform.projective_point_matrix (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra eva_108
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * weighted_atlas_transform.projective_point_matrix (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have weighted_idempotent_presentation : ∀ j, D.g w 0 j = d * weighted_atlas_transform.projective_point_matrix (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.exists_uniform_weight_relation eva_108
  rw [ev, ev, weighted_idempotent_presentation, weighted_idempotent_presentation]
  ring

theorem affine_pair_value_eq (D : weighted_atlas_transform.Data_1 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • weighted_atlas_transform.projective_point_matrix (N v) 0)
    {s : K × K} (hs : s ≠ 0) : affine_pair_value hM N D.z s = (D.h hM).exi_113 s := by
  have ex : ∃ E : weighted_atlas_transform.Data_1 M k, (∀ v, E.g v = weighted_atlas_transform.projective_point_matrix (N v)) ∧ E.z = D.z :=
    ⟨tra_117 (injective_of_projective_separation D hg) D.int, fun _ => rfl, rfl⟩
  unfold affine_pair_value
  rw [dite_cond_eq_true (eq_true ex)]
  obtain ⟨h_loc_2252, h_loc_8389⟩ := ex.choose_spec
  have key := weighted_atlas_transform.data_reindex_shift ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [h_loc_2252 v]; exact hc⟩)
    (fun v => by rw [h_loc_8389]; simp [Mri_100.scalar_action_zero])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [Mri_100.scalar_action_zero] using key.symm

theorem exists_projective_data {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) (ρ v)) : ∃ D : weighted_atlas_transform.Data_1 M k, (∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨tra_117 hN hz, fun _ => rfl, rfl, rfl⟩
private theorem finite_fiber_of_injective_points {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : affine_pair_value hM N z s = (tra_117 hN hz).exi_107.exi_113 s := by
  exact affine_pair_value_eq hM (tra_117 hN hz) N (fun _ => ⟨1, (one_smul K _).symm⟩) hs

private theorem fiber_eq_zero_of_ne_zero (D : weighted_atlas_transform.Data_1 M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.exi_107.exi_113 s = 0 := by
  let D₀ : weighted_atlas_transform.Data_1 M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := weighted_atlas_transform.data_reindex_shift D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [weighted_atlas_transform.fiber_value_eq_zero D₀ s hs, Mri_100.scalar_action_zero] using drop
theorem affine_pair_dist {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (hz' : ∀ v, ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (affine_pair_value hM N z s) (affine_pair_value hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ MetricCone.isi_100 (affine_pair_value hM N z s) ≤ ∑ v, MetricCone.isi_100 (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [finite_fiber_of_injective_points hM hN hz hs, finite_fiber_of_injective_points hM hN hz' hs]
  constructor
  · exact weighted_atlas_transform.dist_eval_le_sum_dist (tra_117 hN hz) (tra_117 hN hz') rfl s hs
  · have key := weighted_atlas_transform.dist_eval_le_sum_dist (tra_117 hN hz) (tra_117 (M := M) hN fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion) rfl s hs
    rwa [fiber_eq_zero_of_ne_zero (M := M) (tra_117 hN fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion) (fun _ => rfl) hs] at key
theorem affine_pair_metric_cone_identity {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    MetricCone.isi_100 (affine_pair_value hM N z s) = MetricCone.isi_100 (affine_pair_value hM N z s') := by
  choose ρ hz using hz
  rw [finite_fiber_of_injective_points hM hN hz hs, finite_fiber_of_injective_points hM hN hz hs', ← sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _),
    Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, weighted_atlas_transform.FixedPairDecomposition.theta_level_independent_of_point _ hs hs']
theorem integral_block_form_injective : Function.Injective (integral_block_form K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [integral_block_form]
theorem twisted_sum_bounded_filtration (ρ : ℕ) (x : M.F) : weighted_atlas_transform.is_bounded_integral_filtration (exists_nonzero_twisted_power_sum ρ x) ρ := by
  refine .scale_radius_of_rounded_steps (fun a => ?_) (Mri_100.bounded_filtration_truncate _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [exists_nonzero_twisted_power_sum, Mri_100.truncated_filtration_step, NNReal.coe_natCast, low, high, Mri_100.rounded_filtration_step, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem image_univ_fin_three (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem interpolation_sum_eq_coeff {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := by
  exact Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem affine_pair_value_eq_1 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (s : OnePoint K) : perfect_field_interpolant p N z s = affine_pair_value hM N z (weighted_atlas_transform.field_range_le_of_ratios_generate s) := by
  classical
  choose ρ hz using hz
  have exists_algebraic_specialization_unit : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by induction s using OnePoint.rec <;> simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  have monotone_scale_operator_estimate : ∀ v, (tra_117 hN hz).polynomial_expression_bound_map_of_monomials v (weighted_atlas_transform.field_range_le_of_ratios_generate (N v)) = 0 := fun v => by
    show weighted_atlas_transform.projective_point_matrix (N v) 0 0 * (weighted_atlas_transform.field_range_le_of_ratios_generate (N v)).1 + weighted_atlas_transform.projective_point_matrix (N v) 0 1 * (weighted_atlas_transform.field_range_le_of_ratios_generate (N v)).2 = 0
    generalize N v = t
    induction t using OnePoint.rec <;> simp [weighted_atlas_transform.projective_point_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have H := weighted_atlas_transform.Data_1.constant_coordinate_relation (tra_117 hN hz) (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (Finset.univ.image N)
    (Function.extend N z 0) N (fun v => by simp) monotone_scale_operator_estimate fun v => (hN.extend_apply z 0 v).symm
  have e := (PrimeLocalAnalysis.transcendental_submodule_condition p (Finset.univ.image N) (Function.extend N z 0)).dist_le_of_approx_minimizers H
  simp only [dist_self, Finset.sum_const_zero] at e
  rw [finite_fiber_of_injective_points hM hN hz exists_algebraic_specialization_unit, perfect_field_interpolant, ← PrimeLocalAnalysis.finite_fiber_map_eq_modification, dist_le_zero.1 e]
  simp only [weighted_atlas_transform.FixedPairDecomposition.specialization_field_range, weighted_atlas_transform.ThresholdIndexedPath.specialization_zero_identity]

theorem interpolate_dist_and_size_le {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (perfect_field_interpolant p N z s) (perfect_field_interpolant p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ MetricCone.isi_100 (perfect_field_interpolant p N z s) ≤ ∑ v, MetricCone.isi_100 (z v) := by
  have dist_le : ∀ z z' : Fin k → M.F,
      dist (perfect_field_interpolant p N z s) (perfect_field_interpolant p N z' s) ≤ ∑ v, dist (z v) (z' v) := fun z z' => by
    classical
    have exists_eval_growth_lipschitz := Mri_100.lipschitz_with_one_pullback (weighted_atlas_transform.IterateGrowthBounds.ev (Λ := weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (M := M) s) (weighted_atlas_transform.IterateGrowthBounds.eval_aeval_eq s)
      (weighted_atlas_transform.IterateGrowthBounds.top_filtration_apply s)
    have d := exists_eval_growth_lipschitz.dist_le_mul (PrimeLocalAnalysis.linear_relation_space p (Finset.univ.image N) (Function.extend N z 0))
      (PrimeLocalAnalysis.linear_relation_space p (Finset.univ.image N) (Function.extend N z' 0))
    have H := (PrimeLocalAnalysis.transcendental_submodule_condition p (Finset.univ.image N) (Function.extend N z 0)).dist_le_of_approx_minimizers
      (PrimeLocalAnalysis.transcendental_submodule_condition p (Finset.univ.image N) (Function.extend N z' 0))
    rw [interpolation_sum_eq_coeff hN] at H
    simp only [hN.extend_apply] at H
    rw [NNReal.coe_one, one_mul] at d
    rw [perfect_field_interpolant, perfect_field_interpolant, ← PrimeLocalAnalysis.finite_fiber_map_eq_modification, ← PrimeLocalAnalysis.finite_fiber_map_eq_modification]
    exact d.trans H
  refine ⟨dist_le z z', ?_⟩
  have zero : perfect_field_interpolant p N (fun _ => (0 : M.F)) s = 0 := by
    have exists_algebraic_specialization_unit : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by induction s using OnePoint.rec <;> simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
    rw [affine_pair_value_eq_1 hM p hN (fun _ => ⟨0, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩) s,
      finite_fiber_of_injective_points hM hN (ρ := fun _ => 0) (fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion) exists_algebraic_specialization_unit]
    exact fiber_eq_zero_of_ne_zero _ (fun _ => rfl) exists_algebraic_specialization_unit
  have := dist_le z fun _ => 0
  rwa [zero] at this

theorem interpolant_norm_independent {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    MetricCone.isi_100 (perfect_field_interpolant p N z s) = MetricCone.isi_100 (perfect_field_interpolant p N z s') := PrimeLocalAnalysis.finite_modification_basepoint_independent p _ _ s s'
theorem triple_pairing_identity (x y z : M.F) : let h := perfect_field_interpolant p (integral_block_form K) ![x, y, z] (0 : K)
    MetricCone.isi_100 h ^ 2 ≤ MetricCone.matrix_family_bilinear_form x h + MetricCone.matrix_family_bilinear_form (y ⊞₂ z) h := by
  rw [perfect_field_interpolant, image_univ_fin_three]
  have inj := integral_block_form_injective (K := K)
  have main := three_point_pairing_identity p hM (integral_block_form K 0) (integral_block_form K 1) (integral_block_form K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (integral_block_form K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  exact main
omit hM in
theorem smul_perfect_field_interpolant (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • perfect_field_interpolant p N z s = perfect_field_interpolant p N (fun v => g • z v) s := by
  classical
  refine (PrimeLocalAnalysis.measure_hom_of_singleton_bounds p _ _ s (W.act.hom g) (W.ratio_multiplier_eq g Unit)).symm.trans (PrimeLocalAnalysis.finite_point_modification_congr p _ _ _ s fun v wed_100 => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 wed_100
  simp only [hN.extend_apply]; rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : NormalizedMeasureAction K) {Γ Δ : Type}
theorem scaled_pair_norm_sq_1 (l : ℝ≥0) {Z : characteristic_locus → Γ} (h : Loc Z) : MetricCone.isi_100 (scaled_pair_sum W l Z) ^ 2 = l ^ 2 * PrimeLocalAnalysis.H Z := by
  rw [← PrimeLocalAnalysis.local_value_sq_eq (W := W) h, ← mul_pow, ← gauss_valuation_smul]
  rfl
theorem scaled_pair_bilinear (l l' : ℝ≥0) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : PrimeLocalAnalysis.observable_relation Z' Z) :
    MetricCone.matrix_family_bilinear_form (scaled_pair_sum W l Z) (scaled_pair_sum W l' Z') = l * l' * PrimeLocalAnalysis.H Z' := by
  rw [← PrimeLocalAnalysis.pairing_eq_entropy_of_observable (W := W) h h', ← bilinear_form_smul_invariant]
  rfl
theorem trace_height_sqrt_bound (l : ℝ≥0) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') : dist (scaled_pair_sum W l Z) (scaled_pair_sum W l Z') ≤
    l * (√(PrimeLocalAnalysis.H (PrimeLocalAnalysis.exi_114 Z Z') - PrimeLocalAnalysis.H Z') + √(PrimeLocalAnalysis.H (PrimeLocalAnalysis.exi_114 Z Z') - PrimeLocalAnalysis.H Z)) :=
  (MetricCone.dist_smul_smul l _ _).trans_le (mul_le_mul_of_nonneg_left (PrimeLocalAnalysis.prime_power_shift_estimate h h') l.coe_nonneg)
theorem scaled_pair_sum_reindex_1 (g : configuration_permutation_subgroup) (l : ℝ≥0) {Z : characteristic_locus → Γ} (h : Loc Z) : g • scaled_pair_sum W l Z = scaled_pair_sum W l (prime_power_lift_condition_reindex g Z) :=
  (W.permutation_smul g l _).trans (congrArg (l • ·) (PrimeLocalAnalysis.smul_local_observable g h))
private theorem theta_level_eq_scaled_gaussian (l : ℝ≥0) {Z : characteristic_locus → Γ} (h : Loc Z) :
    (scaled_pair_sum W l Z).exists_computable_theta_level = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(PrimeLocalAnalysis.H Z) * z := by
  have law : (W.F (configuration_space.F (Setoid.ker Z))).exists_computable_theta_level = _ := PrimeLocalAnalysis.valuation_measure_eq_gaussian h
  rw [scaled_pair_sum, Mri_100.distribution_smul, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (PrimeLocalAnalysis.entropy_nonneg Z), PrimeLocalAnalysis.entropy_nonneg Z]
theorem scaled_pair_estimate_1 (l : ℝ≥0) {Z : characteristic_locus → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (scaled_pair_sum W l Z) (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum W l Z)) ≤ 2 + 2 * (l ^ 2 * PrimeLocalAnalysis.H Z) / ρ := by
  have tail := PrimeIntegrals_4.dist_approximation_le_1 (theta_level_eq_scaled_gaussian W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := Mri_100.dist_discretization_le (θ := 0) one_pos (scaled_pair_sum W l Z)
  have clip := (Mri_100.lipschitz_scaled_projection (ρ : ℝ≥0)).dist_le_mul (scaled_pair_sum W l Z) ((scaled_pair_sum W l Z).modular_transition 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (PrimeLocalAnalysis.entropy_nonneg Z), NNReal.coe_natCast] at tail
  rw [show Ari_102.paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  refine (dist_triangle _ ((scaled_pair_sum W l Z).prime_weight_bound_of_uniform_estimate ρ) _).trans ?_
  unfold exists_nonzero_twisted_power_sum; linarith [clip.trans round]

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
