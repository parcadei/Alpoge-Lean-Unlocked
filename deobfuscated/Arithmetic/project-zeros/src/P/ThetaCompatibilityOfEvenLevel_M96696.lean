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
  obtain ⟨c, hR, hz, hk⟩ := exists_cell_measure_of_steps h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem weighted_compatibility_of_core (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : WeightedTransformCompatibility n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (core_of_compatible_pair p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (exists_cell_measure_of_steps h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem ultraproduct_order_transfer_scalar_action (f : M.Sub Unit →o N.Sub Unit) (wed_100 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : Mri_100.ultraproduct_order_hom_transfer f wed_100 ht (filtration_eq_self_of_bounded R ((κ • n).represents_ultralimit_scalar_action θ)) =
      filtration_eq_self_of_bounded R ((κ • Mri_100.ultraproduct_order_hom_transfer f wed_100 ht n).represents_ultralimit_scalar_action θ) := by
  rw [filtration_eq_self_of_bounded, filtration_eq_self_of_bounded, ← Mri_100.filtration_map_smul_1]
  ext a
  simp only [Mri_100.map_filtration_step, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, Mri_100.shift_step, apply_ite f, ht,
    Mri_100.map_bot_eq_bot f wed_100]
namespace WeightedTransformCompatibility
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : weighted_atlas_transform.CoreHypotheses M} (h : WeightedTransformCompatibility n n' κ θ R c)
include h
theorem the_104 {x} (hx : Mri_100.weighted_witt_matrix_condition n n' x) : Mri_100.weighted_witt_matrix_condition c.z c.z' x := fun a => h.coo_107 _ (hx a)
theorem local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition n n' c.z ∧ Mri_100.weighted_witt_matrix_condition n n' c.z' :=
  h.adj_100.weighted_matrix_conditions_1 c.adj_100 (h.the_104 h.adj_100.weighted_matrix_condition_self) (h.the_104 h.adj_100.weighted_matrix_self)
theorem weighted_matrix_condition_both {u u'} (hu : Mri_100.compatible_ring_filtrations u u') (h₁ : Mri_100.weighted_witt_matrix_condition u u' n) (h₂ : Mri_100.weighted_witt_matrix_condition u u' n') :
    Mri_100.weighted_witt_matrix_condition u u' c.z ∧ Mri_100.weighted_witt_matrix_condition u u' c.z' :=
  (fun k => hu.weighted_matrix_conditions_1 c.adj_100 (h.the_104 k.1) (h.the_104 k.2)) (h.adj_100.weighted_matrix_conditions_1 hu h₁ h₂)
theorem compatible_pair_unique {y} (hy : Mri_100.compatible_ring_filtrations c.z y) (hk : Mri_100.weighted_witt_matrix_condition n n' y) : c.z' = y :=
  (c.adj_100.eq_of_compatible_weighted_pair hy (h.the_104 hk)).symm
theorem step_trichotomy (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [Mri_100.shift_step, Mri_100.smul_step_bounds hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem dist_le_of_approx_minimizers (hM : M.paired_integrals_eq_diagonal = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.prime_weight_bound_of_uniform_estimate ϱ) + 2 / κ := by
  have hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R) ≤ 1 := by
    have := Mri_100.dist_discretization_le (θ := 0) one_pos (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← filtration_eq_self_of_bounded, ← h.z] at this
  have hc : (κ • n).prime_weight_bound_of_uniform_estimate R = κ • n.prime_weight_bound_of_uniform_estimate ϱ := by rw [hR, Mri_100.prime_weight_mul_1 hκ]
  have l := (Mri_100.lipschitz_scaled_projection (L := M.Sub Unit) R).dist_le_mul ((κ • n).represents_ultralimit_scalar_action θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).represents_ultralimit_scalar_action θ).prime_weight_bound_of_uniform_estimate R) ((κ • n).prime_weight_bound_of_uniform_estimate R) (κ • n)
  rw [NNReal.coe_one, one_mul, Mri_100.dist_scalar_action hm, hc] at l
  rw [hc, MetricCone.dist_smul_smul] at t
  refine ⟨?_, ((c.adj_100.smul κ⁻¹).galois_family_estimate h.adj_100 (h.adj_100.weighted_matrix_condition_smul_2 h.local_derivation_defect_le.2 κ⁻¹)
    fun a => (h.the_104 h.adj_100.weighted_matrix_condition_self a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, MetricCone.dist_smul_smul, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.prime_weight_bound_of_uniform_estimate ϱ) n] at this
    linarith
end WeightedTransformCompatibility

section h_arg_8235
variable (e : weighted_atlas_transform.CoreHypotheses M) {x : ℤ → M.F} {R : ℕ}
private theorem filtration_step_inf_eq (hx : ∀ m, is_bounded_integral_filtration (x m) R) : ∃ y : M.F, is_bounded_integral_filtration y R ∧
    Mri_100.weighted_witt_matrix_condition e.z e.z' y ∧ ∀ m t, y.step t ⊓ local_sq_error_cutoff_estimate e m = (x m).step t ⊓ local_sq_error_cutoff_estimate e m := by
  set s : ℝ → M.Sub Unit := fun a => (mem_adjoin_iff_exists_preimage e).sup fun m => local_sq_error_cutoff_estimate e m ⊓ (x m).step a
  have h_loc_22320 : ∀ a, val (s a) = ∑ m ∈ mem_adjoin_iff_exists_preimage e, val (local_sq_error_cutoff_estimate e m ⊓ (x m).step a) :=
    fun a => val_finset_sup_eq_sum _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (core_sup_eq_top e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨Mri_100.reindex_bounded_family s (Mri_100.filtration_valuation_sum_bound (fun j : mem_adjoin_iff_exists_preimage e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => filtration_compatible_finset_sup (mem_adjoin_iff_exists_preimage e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (mem_adjoin_iff_exists_preimage e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [h_loc_22320, h_loc_22320, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => Con_101.inf_val_sub_le _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (mem_adjoin_iff_exists_preimage e) fun m => val ((x m).step a)]
    rw [h_loc_22320]
    exact Finset.sum_le_sum fun m _ => Con_101.val_mono inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ mem_adjoin_iff_exists_preimage e) =>
      Con_101.inf_val_sub_le (local_sq_error_cutoff_estimate e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← h_loc_22320] at this
    simp only [inf_top_eq] at this
    rw [← val_finset_sup_eq_sum _ fun _ => le_rfl, core_sup_eq_top] at this
    simp only [Finset.sum_coe_sort (mem_adjoin_iff_exists_preimage e) fun m => paired_integrals_eq_diagonal (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [sup_inf_cutoff (mem_adjoin_iff_exists_preimage e) (A := fun m => local_sq_error_cutoff_estimate e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [cutoff_eq_bot_of_not_mem hm, inf_bot_eq]
theorem exists_compatible_cutoff (cs : ℤ → weighted_atlas_transform.CoreHypotheses M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' (cs m).z') :
    ∃ c, CutoffFiltrationCompatibility e c cs := by
  obtain ⟨y, hy, eventually_residue_span_bound, filtered_coefficient_height_estimate⟩ := filtration_step_inf_eq e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', h_loc_19766⟩ := filtration_step_inf_eq e fun m => (cs m).is_integral_of_jet_coordinates.mono (hR m)
  have adj_100 : Mri_100.compatible_ring_filtrations y y' := by
    refine Mri_100.compatible_pair_of_norm_add (fun a b hab => ?_) ?_
    · refine eq_of_inf_cutoffs_eq (e.adj_100.filtration_compatible_sup_inf (eventually_residue_span_bound a) (ky' b)).2 (Mri_100.filtration_pair_compatible_bot _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, filtered_coefficient_height_estimate, h_loc_19766, ← inf_inf_distrib_right,
        (cs m).adj_100.step_inf_eq_bot_of_positive_sum hab, bot_inf_eq]
    · rw [← Mri_100.pairing_top_eq, ← Mri_100.pairing_top_eq, residual_pairing_cutoff_estimate e.adj_100.filtration_pair_compatible_top eventually_residue_span_bound,
        residual_pairing_cutoff_estimate e.adj_100.filtration_pair_compatible_top ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have dot_product_ad_eq := (cs m).adj_100.weighted_matrix_conditions_1 e.adj_100 (hk m).1 (hk m).2
      rw [top_inf_eq, residual_bilinear_form_identity (filtered_coefficient_height_estimate m), residual_bilinear_form_identity (h_loc_19766 m)]
      exact cutoff_pair_compatible (cs m).adj_100 dot_product_ad_eq.1 dot_product_ad_eq.2 m
  exact ⟨⟨y, y', R, adj_100, hy⟩, ⟨eventually_residue_span_bound, ky'⟩, fun m t => ⟨filtered_coefficient_height_estimate m t, h_loc_19766 m t⟩⟩
end h_arg_8235
def shift_core_hypotheses (c : weighted_atlas_transform.CoreHypotheses M) (k : ℤ) : weighted_atlas_transform.CoreHypotheses M :=
  ⟨c.z.represents_ultralimit_scalar_action k, c.z'.represents_ultralimit_scalar_action (-k), c.R + k.natAbs, c.adj_100.represents_ultralimit_scalar_action k, c.int.represents_ultralimit_scalar_action k⟩
theorem cutoff_matrix_conditions {c : weighted_atlas_transform.CoreHypotheses M} {n n' : M.F}
    (h : Mri_100.weighted_witt_matrix_condition n n' c.z ∧ Mri_100.weighted_witt_matrix_condition n n' c.z') (k : ℤ) :
    Mri_100.weighted_witt_matrix_condition n n' (shift_core_hypotheses c k).z ∧ Mri_100.weighted_witt_matrix_condition n n' (shift_core_hypotheses c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end Ari_102.PrimeLocalAnalysis
