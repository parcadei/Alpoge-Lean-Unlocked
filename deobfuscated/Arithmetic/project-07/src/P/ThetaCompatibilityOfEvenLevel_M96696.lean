module

public import P.ExistsBaseCoordinatesOfGaloisStableLin_M46001
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M N : Fin_101.{0} K}

structure WeightedTransformCompatibility (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : weighted_atlas_transform.CoreHypotheses M) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations n n'
  range : c.R = R
  z : c.z = filtration_eq_self_of_bounded R ((κ • n).represents_ultralimit_scalar_action θ)
  coo_107 : ∀ S, Mri_100.filtration_pair_compatible_1 n n' S → Mri_100.filtration_pair_compatible_1 c.z c.z' S

theorem exists_compatible_weighted_transform {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, WeightedTransformCompatibility n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_cell_measure_of_steps h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem weighted_compatibility_of_core (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    WeightedTransformCompatibility n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (core_of_compatible_pair p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (exists_cell_measure_of_steps h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem ultraproduct_order_transfer_scalar_action (f : M.Sub Unit →o N.Sub Unit) (wed_100 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    Mri_100.ultraproduct_order_hom_transfer f wed_100 ht (filtration_eq_self_of_bounded R ((κ • n).represents_ultralimit_scalar_action θ)) = filtration_eq_self_of_bounded R ((κ • Mri_100.ultraproduct_order_hom_transfer f wed_100 ht n).represents_ultralimit_scalar_action θ) := by
  rw [← Mri_100.filtration_map_smul_1]
  exact congrArg (Mri_100.modular_transition 1 0 one_pos) (Mri_100.transfer_smul_1 f wed_100 ht R ((κ • n).represents_ultralimit_scalar_action θ))

namespace WeightedTransformCompatibility
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : weighted_atlas_transform.CoreHypotheses M} (h : WeightedTransformCompatibility n n' κ θ R c)
include h
theorem the_104 {x} (hx : Mri_100.weighted_witt_matrix_condition n n' x) : Mri_100.weighted_witt_matrix_condition c.z c.z' x := fun a => h.coo_107 _ (hx a)

theorem local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition n n' c.z ∧ Mri_100.weighted_witt_matrix_condition n n' c.z' :=
  h.adj_100.weighted_matrix_conditions_1 c.adj_100 (h.the_104 h.adj_100.weighted_matrix_condition_self) (h.the_104 h.adj_100.weighted_matrix_self)

theorem weighted_matrix_condition_both {u u'} (hu : Mri_100.compatible_ring_filtrations u u') (h₁ : Mri_100.weighted_witt_matrix_condition u u' n) (h₂ : Mri_100.weighted_witt_matrix_condition u u' n') :
    Mri_100.weighted_witt_matrix_condition u u' c.z ∧ Mri_100.weighted_witt_matrix_condition u u' c.z' :=
  have := h.adj_100.weighted_matrix_conditions_1 hu h₁ h₂
  hu.weighted_matrix_conditions_1 c.adj_100 (h.the_104 this.1) (h.the_104 this.2)

theorem compatible_pair_unique {y} (hy : Mri_100.compatible_ring_filtrations c.z y) (hk : Mri_100.weighted_witt_matrix_condition n n' y) : c.z' = y := (c.adj_100.eq_of_compatible_weighted_pair hy (h.the_104 hk)).symm

theorem step_trichotomy (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, Mri_100.smul_step_bounds hκ _ _⟩), .inr (.inl rfl)]

theorem dist_le_of_approx_minimizers (hM : M.paired_integrals_eq_diagonal = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2 / κ := by
  have hM' : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine Mri_100.compatible_ring_filtrations.galois_family_estimate (compatible_pair_smul_1 c.adj_100 _) h.adj_100 ((h.adj_100.filtration_split_iff _).2 ?_) fun a => ?_
    · exact HomogeneousEliminationData.smul ((h.adj_100.filtration_split_iff _).1 h.local_derivation_defect_le.2) _
    · exact (h.the_104 h.adj_100.weighted_matrix_condition_self a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R) ≤ 1 := by
    simpa only [h.z, filtration_eq_self_of_bounded, hM', Real.sqrt_one, mul_one, dist_comm] using
      Mri_100.dist_discretization_le (θ := 0) one_pos (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R)
  have h₂ : dist (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R) ((κ • n).prime_weight_bound_of_uniform_estimate R) ≤ 1 := by
    refine ((Mri_100.lipschitz_scaled_projection _).dist_le_mul _ _).trans ?_
    rwa [Mri_100.dist_scalar_action hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).prime_weight_bound_of_uniform_estimate R) (κ • n) = κ * dist n (n.prime_weight_bound_of_uniform_estimate ϱ) := by
    rw [hR, Mri_100.prime_weight_mul_1 hκ, MetricCone.dist_smul_smul, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R) ((κ • n).prime_weight_bound_of_uniform_estimate R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [MetricCone.dist_smul_smul, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end WeightedTransformCompatibility

section h_arg_8235
variable (e : weighted_atlas_transform.CoreHypotheses M) {x : ℤ → M.F} {R : ℕ}

private theorem filtration_step_inf_eq (hx : ∀ m, is_bounded_integral_filtration (x m) R) : ∃ y : M.F, is_bounded_integral_filtration y R ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' y ∧
    ∀ m t, y.step t ⊓ local_sq_error_cutoff_estimate e m = (x m).step t ⊓ local_sq_error_cutoff_estimate e m := by
  have int : ∀ a : ℝ, ((mem_adjoin_iff_exists_preimage e).sup fun m => (x m).step a ⊓ local_sq_error_cutoff_estimate e m) =
      (mem_adjoin_iff_exists_preimage e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ local_sq_error_cutoff_estimate e m := fun a => by simp only [← (hx _).1 a]
  have low : ((mem_adjoin_iff_exists_preimage e).sup fun m => (x m).step (-R) ⊓ local_sq_error_cutoff_estimate e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact core_sup_eq_top e
  have high : ((mem_adjoin_iff_exists_preimage e).sup fun m => (x m).step (R + 1) ⊓ local_sq_error_cutoff_estimate e m) = ⊥ := by simp [(hx _).2.2]
  have adjoint_sub_eq_smul_imaginary_unit : IsCompleteFiltration fun a : ℝ => (mem_adjoin_iff_exists_preimage e).sup fun m => (x m).step a ⊓ local_sq_error_cutoff_estimate e m := by
    refine .complete_filtration_of_local_constancy (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨adjoint_sub_eq_smul_imaginary_unit.adjoint_sub_eq_smul_imaginary_unit, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [IsCompleteFiltration.step_eq_1]
    exact filtration_compatible_finset_sup _ fun m => inf_le_right
  rw [IsCompleteFiltration.step_eq_1, sup_inf_cutoff _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [cutoff_eq_bot_of_not_mem hm, inf_bot_eq]

theorem exists_compatible_cutoff (cs : ℤ → weighted_atlas_transform.CoreHypotheses M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z') : ∃ c, CutoffFiltrationCompatibility e c cs := by
  obtain ⟨y, int, eventually_residue_span_bound, hy⟩ := filtration_step_inf_eq e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := filtration_step_inf_eq e fun m => (cs m).is_integral_of_jet_coordinates.mono (hR m)
  refine ⟨⟨y, y', R, Mri_100.compatible_pair_of_norm_add (fun a b hab => ?_) ?_, int⟩, ⟨eventually_residue_span_bound, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine eq_of_inf_cutoffs_eq (e.adj_100.filtration_compatible_sup_inf (eventually_residue_span_bound a) (ky' b)).2 (Mri_100.filtration_pair_compatible_bot _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).adj_100.step_inf_eq_bot_of_positive_sum hab]
  · have mean : ∀ {u : M.F}, Mri_100.weighted_witt_matrix_condition e.z e.z' u → u.mul_volume_ball_le_lintegral_of_circle_average = ∑ m ∈ mem_adjoin_iff_exists_preimage e, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (local_sq_error_cutoff_estimate e m)) u := fun hu => by
      simpa [Mri_100.residual_top, Mri_100.bilinear_form_const_left] using residual_pairing_cutoff_estimate e.adj_100.filtration_pair_compatible_top hu
    rw [mean eventually_residue_span_bound, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).adj_100.weighted_matrix_conditions_1 e.adj_100 (hk m).1 (hk m).2
    rw [residual_bilinear_form_identity (hy m), residual_bilinear_form_identity (hy' m)]
    exact cutoff_pair_compatible (cs m).adj_100 swap.1 swap.2 m
end h_arg_8235

def shift_core_hypotheses (c : weighted_atlas_transform.CoreHypotheses M) (k : ℤ) : weighted_atlas_transform.CoreHypotheses M :=
  ⟨c.z.represents_ultralimit_scalar_action k, c.z'.represents_ultralimit_scalar_action (-k), c.R + k.natAbs, c.adj_100.represents_ultralimit_scalar_action k, c.int.represents_ultralimit_scalar_action k⟩

theorem cutoff_matrix_conditions {c : weighted_atlas_transform.CoreHypotheses M} {n n' : M.F} (h : Mri_100.weighted_witt_matrix_condition n n' c.z ∧ Mri_100.weighted_witt_matrix_condition n n' c.z') (k : ℤ) :
    Mri_100.weighted_witt_matrix_condition n n' (shift_core_hypotheses c k).z ∧ Mri_100.weighted_witt_matrix_condition n n' (shift_core_hypotheses c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end Ari_102.PrimeLocalAnalysis
