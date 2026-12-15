module

public import P.ThetaCompatibilityOfEvenLevel_M96696
public import P.AdjointRelationOfTraceSqEq_M61686

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
open Set Mri_100.Flat

def scaled_integer_part (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_scaled_integer_part_iff {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ scaled_integer_part R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [scaled_integer_part, Int.le_floor, le_max_iff, le_min_iff]

theorem scaled_integer_part_mem_interval (R : ℕ) (x : ℝ) : scaled_integer_part R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_scaled_integer_part_iff.2 (.inl (by simp)), ?_⟩
  rw [scaled_integer_part, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem scaled_integer_part_eq_floor {R : ℕ} {x : ℝ} (h : |x| ≤ R) : scaled_integer_part R x = ⌊x⌋ := by
  rw [scaled_integer_part, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_scaled_integer_part (R : ℕ) : Measurable fun x => (scaled_integer_part R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : Fin_101.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : Mri_100.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem scaled_integer_part_representation {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => scaled_integer_part R (f ω)) (filtration_eq_self_of_bounded R x) := by
  have hm := (measurable_scaled_integer_part R).comp (Φ.mea_102 hx)
  refine rep_of_level_sets hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (scaled_integer_part_mem_interval R (f ω)))
  simp only [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.integral_matrix_univ_top.congr ?_; refine (represents_superlevel_step hx _).congr ?_;
    refine Φ.integral_matrix_hypotheses_empty_bot.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, le_scaled_integer_part_iff]

structure Sig_100 (Φ : Mri_100.Flat (M.Sub Unit) ν) (c : weighted_atlas_transform.CoreHypotheses M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.IntegralMatrixHypotheses {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.IntegralMatrixHypotheses {ω | t ≤ -μ ω} (c.z'.step t)

theorem WeightedTransformCompatibility.field_tower_polynomial_criterion {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : weighted_atlas_transform.CoreHypotheses M}
    (h : WeightedTransformCompatibility n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    Sig_100 Φ c fun ω => scaled_integer_part R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => scaled_integer_part R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact scaled_integer_part_representation (Mri_100.Flat.represents_ultralimit_scalar_action (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.mea_102 hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.compatible_pair_unique (Mri_100.Flat.adj_100 hz hu) (Mri_100.Flat.the_104 hn hn' hu)
  exact ⟨Mri_100.Flat.represents_superlevel_step hz, fun t => hz' ▸ Mri_100.Flat.represents_superlevel_step hu t⟩

variable {e c c' : weighted_atlas_transform.CoreHypotheses M} {μ φ ψ : Ω → ℤ}
theorem Sig_100.local_sq_error_cutoff_estimate (h : Sig_100 Φ e μ) (m : ℤ) : Φ.IntegralMatrixHypotheses {ω | μ ω = m} (local_sq_error_cutoff_estimate e m) := by
  refine ((h.z m).log_quadratic_bound (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem Sig_100.shift (h : Sig_100 Φ c φ) (k : ℤ) : Sig_100 Φ (shift_core_hypotheses c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem cutoff_error_family_estimate (he : Sig_100 Φ e μ) (hμ : ∀ ω, μ ω ∈ mem_adjoin_iff_exists_preimage e) {x : M.F} {xs : ℤ → M.F}
    (hx : Mri_100.weighted_witt_matrix_condition e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ local_sq_error_cutoff_estimate e m = (xs m).step t ⊓ local_sq_error_cutoff_estimate e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.IntegralMatrixHypotheses {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.IntegralMatrixHypotheses {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [eq_sup_inf_cutoff (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (IntegralMatrixHypotheses.integral_hypotheses_finite_union _ fun m _ => (hg m).log_quadratic_bound (he.local_sq_error_cutoff_estimate m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem CutoffFiltrationCompatibility.field_tower_polynomial_criterion {cs : ℤ → weighted_atlas_transform.CoreHypotheses M} (h : CutoffFiltrationCompatibility e c cs) (he : Sig_100 Φ e μ) (hμ : ∀ ω, μ ω ∈ mem_adjoin_iff_exists_preimage e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, Sig_100 Φ (cs m) (φ m)) : Sig_100 Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => cutoff_error_family_estimate he hμ h.the_104.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => cutoff_error_family_estimate he hμ h.the_104.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem Sig_100.matrix_action_indicator_estimate [Infinite K] {Λ : ThresholdIndexedPath K} (h : Sig_100 Φ c φ) (h' : Sig_100 Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : TranscendentalParameter Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : Con_101.is_term_conditional_prod ((ξ.matrix_action_value j s c).step a) ((ξ.matrix_action_value j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_power_series_eval_hom hB.compl
  obtain ⟨T, hT⟩ := Φ.exists_power_series_eval_hom hB
  have hT' : Φ.IntegralMatrixHypotheses Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.IntegralMatrixHypotheses {ω | t ≤ u ω} U → Φ.IntegralMatrixHypotheses {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.log_quadratic_bound hS).plane_interpolation_bound ((hV.log_quadratic_bound hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.filtration_eq_of_compl_steps j s c c' (hS.is_compl_step_of_mass_zero hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← Fin_101.val_eq_ratio_multiplier, hT.transfer_of_surjective_reindexing]

end Ari_102.PrimeLocalAnalysis
