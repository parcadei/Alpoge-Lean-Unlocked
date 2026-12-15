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

theorem le_scaled_integer_part_iff {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ scaled_integer_part R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [scaled_integer_part, Int.le_floor, le_max_iff, le_min_iff]

theorem scaled_integer_part_mem_interval (R : ℕ) (x : ℝ) : scaled_integer_part R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_scaled_integer_part_iff.2 (.inl (by simp)), ?_⟩
  rw [scaled_integer_part, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem scaled_integer_part_eq_floor {R : ℕ} {x : ℝ} (h : |x| ≤ R) : scaled_integer_part R x = ⌊x⌋ := by
  rw [scaled_integer_part, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_scaled_integer_part (R : ℕ) : Measurable fun x => (scaled_integer_part R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : Fin_101.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Mri_100.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem scaled_integer_part_mem_lp (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (scaled_integer_part R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurable_scaled_integer_part R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (scaled_integer_part_mem_interval R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem scaled_integer_part_representation {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => scaled_integer_part R (f ω)) (filtration_eq_self_of_bounded R x) := by
  refine rep_of_level_sets ((measurable_scaled_integer_part R).comp (Φ.mea_102 hx)) (scaled_integer_part_mem_lp (Φ.mea_102 hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (scaled_integer_part R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, le_scaled_integer_part_iff]
  rw [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.integral_matrix_univ_top.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (represents_superlevel_step hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.integral_matrix_hypotheses_empty_bot.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure Sig_100 (Φ : Mri_100.Flat (M.Sub Unit) ν) (c : weighted_atlas_transform.CoreHypotheses M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.IntegralMatrixHypotheses {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.IntegralMatrixHypotheses {ω | t ≤ -μ ω} (c.z'.step t)

theorem WeightedTransformCompatibility.field_tower_polynomial_criterion {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : weighted_atlas_transform.CoreHypotheses M} (h : WeightedTransformCompatibility n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : Sig_100 Φ c fun ω => scaled_integer_part R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => scaled_integer_part R (κ * f ω + θ)) c.z := h.z ▸ scaled_integer_part_representation (represents_ultralimit_scalar_action (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.mea_102 hz).neg (Φ.memLp hz).neg
  exact ⟨represents_superlevel_step hz, h.compatible_pair_unique (Mri_100.Flat.adj_100 hz hy) (Mri_100.Flat.the_104 hn hn' hy) ▸ represents_superlevel_step hy⟩

variable {e c c' : weighted_atlas_transform.CoreHypotheses M} {μ φ ψ : Ω → ℤ}
theorem Sig_100.local_sq_error_cutoff_estimate (h : Sig_100 Φ e μ) (m : ℤ) : Φ.IntegralMatrixHypotheses {ω | μ ω = m} (local_sq_error_cutoff_estimate e m) :=
  ((h.z m).log_quadratic_bound (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem Sig_100.shift (h : Sig_100 Φ c φ) (k : ℤ) : Sig_100 Φ (shift_core_hypotheses c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem CutoffFiltrationCompatibility.field_tower_polynomial_criterion {cs : ℤ → weighted_atlas_transform.CoreHypotheses M} (h : CutoffFiltrationCompatibility e c cs) (he : Sig_100 Φ e μ) (hμ : ∀ ω, μ ω ∈ mem_adjoin_iff_exists_preimage e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, Sig_100 Φ (cs m) (φ m)) : Sig_100 Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, Mri_100.filtration_pair_compatible_1 e.z e.z' S →
      (∀ m, S ⊓ local_sq_error_cutoff_estimate e m = T m ⊓ local_sq_error_cutoff_estimate e m) → (∀ m, Φ.IntegralMatrixHypotheses (E m) (T m)) → Φ.IntegralMatrixHypotheses {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [eq_sup_inf_cutoff hS]
      simp only [eq]
      refine (IntegralMatrixHypotheses.integral_hypotheses_finite_union _ fun m _ => (hE m).log_quadratic_bound (he.local_sq_error_cutoff_estimate m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.the_104.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.the_104.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem Sig_100.matrix_action_indicator_estimate [Infinite K] {Λ : ThresholdIndexedPath K} (h : Sig_100 Φ c φ) (h' : Sig_100 Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : TranscendentalParameter Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    Con_101.is_term_conditional_prod ((ξ.matrix_action_value j s c).step a) ((ξ.matrix_action_value j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_power_series_eval_hom hB
  obtain ⟨T, hT⟩ := Φ.exists_power_series_eval_hom hB.compl
  have split : ∀ {E U}, Φ.IntegralMatrixHypotheses E U → finite_lattice_configuration T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.transfer_of_surjective_reindexing]
  refine ξ.filtration_eq_of_compl_steps j s c c' (hS.is_compl_step_of_mass_zero hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).log_quadratic_bound hT).plane_interpolation_bound (((h'.z a).log_quadratic_bound hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).log_quadratic_bound hT).plane_interpolation_bound (((h'.z' a).log_quadratic_bound hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end Ari_102.PrimeLocalAnalysis
