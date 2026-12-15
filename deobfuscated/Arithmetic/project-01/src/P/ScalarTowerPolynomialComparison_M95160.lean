import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.AnalyticNeighborhood_1

open scoped NNReal ENNReal Topology
open Filter AnalyticFieldExtensions_1.B

noncomputable section

theorem power_series_coeff_eq_apply {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem complex_linear_map_regularity {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (log_height_add_le_of_finrank_le : ∀ x y, L (x + y) = L x + L y) (aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := log_height_add_le_of_finrank_le, map_smul' := aeval_smul_of_homogeneous_2 } : E →ₗ[ℂ] F)).analyticAt x

theorem tendsto_of_step_convergence {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (log_height_add_le_of_finrank_le : ∀ x y, L (x + y) = L x + L y) (aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using aeval_smul_of_homogeneous_2 0 0
  have := (complex_linear_map_regularity L log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 0).continuousAt.tendsto
  rwa [h0] at this

theorem exists_pos_uniform_lower_bound {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem exists_common_radius_of_analytic (h_arg_4519 : analytic_section_polynomial_condition) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ analytic_power_series σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, polyradius_norm (fun _ => δ') (F i) < ⊤ := by
  simp only [analytic_power_series, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := exists_pos_uniform_lower_bound (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' prime_measure_eq_3 i => lt_of_le_of_lt
    (h_arg_4519 σ _ _ (fun j => prime_measure_eq_3.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem analytic_of_finite_polyradius_norm {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : polyradius_norm (fun _ => δ) f < ⊤) : f ∈ analytic_power_series σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem eval_mul_of_convergent (h_arg_1797 : mv_power_series_eval_algebra_laws) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergent_power_series ρ) (hg : g ∈ convergent_power_series ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • pow_smul_mem_filtration y α) (ev f y) ∧
      ‖ev f y‖ ≤ (polyradius_norm ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  h_arg_1797 σ ℂ (by simp) ρ y hy f hf g hg

theorem convergent_power_series_add (finite_type_condition_12 : section_derivative_polynomial_condition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ convergent_power_series ρ) (hg : g ∈ convergent_power_series ρ) : f + g ∈ convergent_power_series ρ :=
  lt_of_le_of_lt (finite_type_condition_12 σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem smul_mem_series_bound (finite_type_condition_12 : section_derivative_polynomial_condition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ convergent_power_series ρ) : c • f ∈ convergent_power_series ρ := by
  show polyradius_norm ρ (c • f) < ⊤
  rw [(finite_type_condition_12 σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem sub_eq_add_neg_one_smul {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem power_series_sub_mem (finite_type_condition_12 : section_derivative_polynomial_condition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ convergent_power_series ρ) (hg : g ∈ convergent_power_series ρ) : f - g ∈ convergent_power_series ρ := by
  rw [sub_eq_add_neg_one_smul]; exact convergent_power_series_add finite_type_condition_12 hf (smul_mem_series_bound finite_type_condition_12 _ hg)

theorem mul_mem_homogeneous_relation (h_arg_4042 : section_analytic_polynomial_condition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ convergent_power_series ρ) (hg : g ∈ convergent_power_series ρ) : f * g ∈ convergent_power_series ρ :=
  lt_of_le_of_lt (h_arg_4042 σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem sum_mem_convergent_power_series (finite_type_condition_12 : section_derivative_polynomial_condition) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ convergent_power_series ρ) : ∑ i ∈ s, F i ∈ convergent_power_series ρ := by
  refine Finset.sum_induction F (fun g => g ∈ convergent_power_series ρ) (fun a b ha hb => convergent_power_series_add finite_type_condition_12 ha hb) ?_ h
  show polyradius_norm ρ 0 < ⊤
  rw [polyradius_norm_zero]; exact ENNReal.zero_lt_top

theorem ev_sub (finite_type_condition_12 : section_derivative_polynomial_condition) (h_arg_1797 : mv_power_series_eval_algebra_laws) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergent_power_series ρ) (hg : g ∈ convergent_power_series ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [sub_eq_add_neg_one_smul, (eval_mul_of_convergent h_arg_1797 hy hf (smul_mem_series_bound finite_type_condition_12 (-1) hg)).2.2.1, (eval_mul_of_convergent h_arg_1797 hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem ev_finset_sum (finite_type_condition_12 : section_derivative_polynomial_condition) (h_arg_1797 : mv_power_series_eval_algebra_laws) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ convergent_power_series ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev eval_mv_power_series; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (eval_mul_of_convergent h_arg_1797 hy (h a (Finset.mem_insert_self a s))
        (sum_mem_convergent_power_series finite_type_condition_12 s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem monomial_eval_zero {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    pow_smul_mem_filtration (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold pow_smul_mem_filtration
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem eval_zero_eq_constant_coeff {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev eval_mv_power_series
  rw [tsum_eq_single 0]
  · simp [monomial_eval_zero]
  · intro b hb; simp [monomial_eval_zero, hb]

theorem witt_lift_coeff_indicator {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = pow_smul_mem_filtration y α := by
  classical
  unfold ev eval_mv_power_series
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem polyradius_norm_monomial_one {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    polyradius_norm ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold polyradius_norm
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem analytic_at_eval_two_witt_period (h_loc_22625 : analytic_at_zero_iff_eventually_power_series) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ analytic_power_series σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (h_loc_22625 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem eventually_homogeneous_vanishing_bound {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem enorm_le_of_norm_le_to_real {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem constant_weight_ne_zero {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem norm_weight_ne_top {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem lt_top_of_mul_lt_top {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem analytic_matrix_of_scalar_extension (projective_scalar_extension : analytic_evaluation_condition) : AnalyticFieldExtensions_1.F.analytic_polynomial_lift_condition := by
  intro M r h hh stable_subspace_of_commuting_span hrk
  have h_loc_2086 : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (exists_section_derivative_matrix h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [exists_section_derivative_matrix, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := projective_scalar_extension (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ dif_105 => by
      rw [h_loc_2086] at dif_105
      filter_upwards [stable_subspace_of_commuting_span k e₁ e₂ dif_105] with x hx
      rw [h_loc_2086]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (exists_section_derivative_matrix h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank exists_section_derivative_matrix
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def split_coordinates {Λ NilpotentPeriodMap I : Type} (v : Λ ⊕ (NilpotentPeriodMap ⊕ I) → ℂ) : (Λ → ℂ) × (NilpotentPeriodMap → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def join_coordinates {Λ NilpotentPeriodMap I : Type} (w : (Λ → ℂ) × (NilpotentPeriodMap → ℂ) × (I → ℂ)) : Λ ⊕ (NilpotentPeriodMap ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem tendsto_parameter_embedding {Λ NilpotentPeriodMap I : Type} [Fintype Λ] [Fintype NilpotentPeriodMap] [Fintype I] :
    Tendsto (join_coordinates (Λ := Λ) (NilpotentPeriodMap := NilpotentPeriodMap) (I := I)) (𝓝 0) (𝓝 0) :=
  tendsto_of_step_convergence _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def extend_multiindex {NilpotentPeriodMap I : Type} [Fintype NilpotentPeriodMap] [Fintype I] {n : ℕ} (α : I → Fin n) : NilpotentPeriodMap ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem extend_exponent_apply {NilpotentPeriodMap I : Type} [Fintype NilpotentPeriodMap] [Fintype I] {n : ℕ} (α : I → Fin n) (k : NilpotentPeriodMap ⊕ I) :
    extend_multiindex α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def right_index_finset (NilpotentPeriodMap I : Type) [Fintype I] : Finset (NilpotentPeriodMap ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem ev_restrict_right_degree (NilpotentPeriodMap I : Type) [Fintype NilpotentPeriodMap] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (NilpotentPeriodMap ⊕ I) ℂ) (ν : NilpotentPeriodMap → ℂ) (t : I → ℂ) :
    ev (restrict_series_degree (right_index_finset NilpotentPeriodMap I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (extend_multiindex α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have h_loc_6245 : Function.Injective (extend_multiindex (NilpotentPeriodMap := NilpotentPeriodMap) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [extend_exponent_apply, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : NilpotentPeriodMap ⊕ I →₀ ℕ, ∑ k ∈ right_index_finset NilpotentPeriodMap I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [right_index_finset, Finset.sum_map]
  unfold ev eval_mv_power_series
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image extend_multiindex)]
  · rw [Finset.sum_image (fun a _ b _ h => h_loc_6245 h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have h_exists_120 : (∑ k ∈ right_index_finset NilpotentPeriodMap I, (extend_multiindex α) k) < n ∧ ∀ k, k ∉ right_index_finset NilpotentPeriodMap I → (extend_multiindex α) k = 0 := by
        refine ⟨by rw [hS]; simpa [extend_exponent_apply] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [right_index_finset]) hk
      simp only [power_series_coeff_eq_apply, restrict_series_degree]
      rw [if_pos h_exists_120]
      simp [pow_smul_mem_filtration, Fintype.prod_sum_type, extend_exponent_apply, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [power_series_coeff_eq_apply, restrict_series_degree]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ right_index_finset NilpotentPeriodMap I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [right_index_finset])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [extend_exponent_apply]; exact (hc.2 (Sum.inl j) (by simp [right_index_finset])).symm
        · rfl
    · simp

theorem polyradius_norm_restrict_degree_le {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : polyradius_norm ρ (restrict_series_degree S n f) ≤ polyradius_norm ρ f := by
  unfold polyradius_norm
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [power_series_coeff_eq_apply, restrict_series_degree]
  split_ifs <;> simp

def specialize_left_series {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem analytic_specialization_criterion (finite_type_condition_12 : section_derivative_polynomial_condition) (h_arg_4519 : analytic_section_polynomial_condition) (h_arg_1797 : mv_power_series_eval_algebra_laws) (h_loc_22625 : analytic_at_zero_iff_eventually_power_series) (finite_index_condition_13 : restricted_power_series_error_bound) (finite_index_condition_46 : analytic_polynomial_hypothesis_7)
    (h_arg_10923 : power_series_evaluation_compatibility_1) : AnalyticFieldExtensions_1.F.uniform_polynomial_remainder_bound := by
  intro Λ NilpotentPeriodMap I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (split_coordinates v)) 0 :=
    AnalyticAt.comp (g := φ) (f := split_coordinates) (x := 0) hφ
      (complex_linear_map_regularity (split_coordinates (Λ := Λ) (NilpotentPeriodMap := NilpotentPeriodMap) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, pairing_sub_left, hfe⟩ := (h_loc_22625 _ _).mp hφ'
  obtain ⟨ρ₀, h_le_1312, h_arg_963⟩ := exists_common_radius_of_analytic h_arg_4519 (fun _ : Unit => fs) (fun _ => pairing_sub_left)
  have hW : polyradius_norm (fun _ => ρ₀) fs < ⊤ := h_arg_963 ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : NilpotentPeriodMap ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : polyradius_norm (fun _ => ρ₀) fs =
      ∑' β : NilpotentPeriodMap ⊕ I →₀ ℕ, polyradius_norm (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := finite_index_condition_46 Λ (NilpotentPeriodMap ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have exists_bounded_automorphy_factor_1 : ∀ β : NilpotentPeriodMap ⊕ I →₀ ℕ, polyradius_norm (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : polyradius_norm (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ polyradius_norm (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => polyradius_norm (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact lt_top_of_mul_lt_top (lt_of_le_of_lt h1 hW) (constant_weight_ne_zero h_le_1312 β)
  set W₀ : ℝ := (polyradius_norm (fun _ => ρ₀) fs).toReal with h_loc_19809
  set has_scaled_derivative_denominators : ℝ := ∑ α : I → Fin n', (polyradius_norm (fun _ : Λ => ρ₀) (slice fs (extend_multiindex (NilpotentPeriodMap := NilpotentPeriodMap) α))).toReal
    with h_loc_4856
  have h_le_7157 : 0 ≤ has_scaled_derivative_denominators := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h_ne_zero_699 : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨has_scaled_derivative_denominators + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (extend_multiindex (NilpotentPeriodMap := NilpotentPeriodMap) α)),
    fun α => analytic_at_eval_two_witt_period h_loc_22625 (analytic_of_finite_polyradius_norm h_le_1312 (exists_bounded_automorphy_factor_1 _)), ?_⟩
  have exi_115 : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (NilpotentPeriodMap → ℂ) × (I → ℂ)), φ w = ev fs (join_coordinates w) :=
    tendsto_parameter_embedding.eventually hfe
  filter_upwards [exi_115, eventually_homogeneous_vanishing_bound (E := (Λ → ℂ) × (NilpotentPeriodMap → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast h_le_1312)] with w hw eval2_smul_of_is_homogeneous
  rcases w with ⟨lam, ν, t⟩
  have h_lt_1248 : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) eval2_smul_of_is_homogeneous
  have h_lt_461 : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) eval2_smul_of_is_homogeneous
  have h_loc_4764 : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) eval2_smul_of_is_homogeneous
  have homogeneous_pred : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans h_lt_1248.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans h_lt_461.le
    · exact (norm_le_pi_norm t i).trans h_loc_4764.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (extend_multiindex (NilpotentPeriodMap := NilpotentPeriodMap) α)) lam‖ ≤ has_scaled_derivative_denominators := by
    intro α
    refine ((eval_mul_of_convergent h_arg_1797 (ρ := fun _ => ρ₀) homogeneous_pred (exists_bounded_automorphy_factor_1 (extend_multiindex α)) (exists_bounded_automorphy_factor_1 (extend_multiindex α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (polyradius_norm (fun _ : Λ => ρ₀) (slice fs (extend_multiindex (NilpotentPeriodMap := NilpotentPeriodMap) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (NilpotentPeriodMap ⊕ I) ℂ := specialize_left_series fs lam with hg
  have h_le_472 : polyradius_norm (fun _ => ρ₀) g ≤ polyradius_norm (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold polyradius_norm
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact enorm_le_of_norm_le_to_real (exists_bounded_automorphy_factor_1 β).ne
      (eval_mul_of_convergent h_arg_1797 (ρ := fun _ => ρ₀) homogeneous_pred (exists_bounded_automorphy_factor_1 β) (exists_bounded_automorphy_factor_1 β)).2.1
  have h_finite_119 : polyradius_norm (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt h_le_472 hW
  have h_loc_13235 : polyradius_norm (Sum.elim (fun _ : Λ => ρ₀) (fun _ : NilpotentPeriodMap ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have h_loc_18562 : ev g (Sum.elim ν t) = ev fs (join_coordinates (lam, ν, t)) :=
    (h_arg_10923.1 Λ (NilpotentPeriodMap ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs h_loc_13235 lam (Sum.elim ν t) homogeneous_pred hx).tsum_eq
  have hei_109 : restrict_series_degree (right_index_finset NilpotentPeriodMap I) n' g ∈ convergent_power_series (fun _ => ρ₀) :=
    lt_of_le_of_lt (polyradius_norm_restrict_degree_le _ _ _ _) h_finite_119
  have hsub := ev_sub finite_type_condition_12 h_arg_1797 hx (show g ∈ convergent_power_series (fun _ => ρ₀) from h_finite_119) hei_109
  have mul_map_div_of_fixed := ev_restrict_right_degree NilpotentPeriodMap I n' g ν t
  have hB := finite_index_condition_13 (NilpotentPeriodMap ⊕ I) (right_index_finset NilpotentPeriodMap I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) h_le_1312
    (by exact_mod_cast h_loc_4764.le) (by exact_mod_cast h_lt_461.le) h_finite_119
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [right_index_finset])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [right_index_finset]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (extend_multiindex (NilpotentPeriodMap := NilpotentPeriodMap) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - restrict_series_degree (right_index_finset NilpotentPeriodMap I) n' g) (Sum.elim ν t) := by
    rw [hsub, mul_map_div_of_fixed, h_loc_18562, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have h_le_8422 : (polyradius_norm (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne h_le_472
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have rea_104 : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right h_le_8422 hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg h_ne_zero_699 (mul_nonneg (pow_nonneg hq n') rea_104),
    mul_nonneg h_ne_zero_699 (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg h_le_7157 (add_nonneg (pow_nonneg hr1 n') rea_104),
    mul_nonneg h_ne_zero_699 (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg h_ne_zero_699 (mul_nonneg hq rea_104)]

def optional_complex_coordinate {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def none_exponent {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def restrict_series_to_option_origin {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (none_exponent k)

theorem finsupp_embedding_injective {Y : Type} : Function.Injective (none_exponent (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [none_exponent] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem monomial_eval_single_coordinate {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    pow_smul_mem_filtration (optional_complex_coordinate (Y := Y) u) (none_exponent k) = u ^ (k ()) := by
  simp [pow_smul_mem_filtration, Fintype.prod_option, optional_complex_coordinate, none_exponent, Finsupp.single_apply]

theorem unit_monomial_eval (v : Unit → ℂ) (k : Unit →₀ ℕ) : pow_smul_mem_filtration v k = v () ^ (k ()) := by
  simp [pow_smul_mem_filtration]

theorem eval_diagonal_series {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (optional_complex_coordinate u) = ev (restrict_series_to_option_origin P) (fun _ => u) := by
  unfold ev eval_mv_power_series
  rw [← (finsupp_embedding_injective (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • pow_smul_mem_filtration (optional_complex_coordinate u) α)]
  · refine tsum_congr fun k => ?_
    simp only [power_series_coeff_eq_apply, restrict_series_to_option_origin, monomial_eval_single_coordinate, unit_monomial_eval]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : pow_smul_mem_filtration (optional_complex_coordinate u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold pow_smul_mem_filtration
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [optional_complex_coordinate, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [none_exponent]
    · simp [none_exponent, hz y]

theorem weight_single_coordinate {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (none_exponent k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, none_exponent, Finsupp.single_apply]

theorem polyradius_norm_axis_restriction_le {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    polyradius_norm (fun _ => ρ) (restrict_series_to_option_origin P) ≤ polyradius_norm (fun _ => ρ) P := by
  unfold polyradius_norm
  have := ENNReal.tsum_comp_le_tsum_of_injective (finsupp_embedding_injective (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [weight_single_coordinate] at this
  exact this

theorem analytic_series_axis_criterion (h_arg_4042 : section_analytic_polynomial_condition) (h_arg_4519 : analytic_section_polynomial_condition) (h_arg_1797 : mv_power_series_eval_algebra_laws) (h_loc_22625 : analytic_at_zero_iff_eventually_power_series) (h_arg_4636 : analytic_series_eq_of_eventually_eq)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ analytic_power_series (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (h_loc_11950 : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have coefficient_linear_map_3 : Tendsto (optional_complex_coordinate (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendsto_of_step_convergence _ (fun x y => by funext o; rcases o with _ | y <;> simp [optional_complex_coordinate])
      (fun c x => by funext o; rcases o with _ | y <;> simp [optional_complex_coordinate])
  have h_loc_14659 : AnalyticAt ℂ (fun u : ℂ => P (optional_complex_coordinate u)) 0 :=
    AnalyticAt.comp (g := P) (f := optional_complex_coordinate) (x := 0)
      (by have h0 : optional_complex_coordinate (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (complex_linear_map_regularity _ (fun x y => by funext o; rcases o with _ | y <;> simp [optional_complex_coordinate])
        (fun c x => by funext o; rcases o with _ | y <;> simp [optional_complex_coordinate]) 0)
  obtain ⟨g, hg, hg0, has_independent_restrictions⟩ := (h_loc_14659.analyticOrderAt_eq_natCast).mp h_loc_11950
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendsto_of_step_convergence _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (complex_linear_map_regularity _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, h_arg_14335⟩ := (h_loc_22625 Unit _).mp hG
  obtain ⟨ρ₁, h_le_7006, h_arg_659⟩ := exists_common_radius_of_analytic h_arg_4519 (fun _ : Unit => gt) (fun _ => hgt)
  have h_mem_1719 : gt ∈ convergent_power_series (fun _ : Unit => ρ₁) := h_arg_659 ρ₁ le_rfl ()
  set h_loc_21596 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with h_loc_10645
  have hXB : h_loc_21596 ∈ convergent_power_series (fun _ : Unit => ρ₁) := by
    show polyradius_norm _ h_loc_21596 < ⊤
    rw [h_loc_10645, polyradius_norm_monomial_one]; exact lt_top_iff_ne_top.mpr (norm_weight_ne_top _ _)
  have h_mem_767 := mul_mem_homogeneous_relation h_arg_4042 hXB h_mem_1719
  have hq : restrict_series_to_option_origin Ps ∈ analytic_power_series Unit := by
    obtain ⟨ρ₂, h_ne_zero_1154, h_arg_4578⟩ := exists_common_radius_of_analytic h_arg_4519 (fun _ : Unit => Ps) (fun _ => hPs)
    exact analytic_of_finite_polyradius_norm h_ne_zero_1154 (lt_of_le_of_lt (polyradius_norm_axis_restriction_le ρ₂ Ps) (h_arg_4578 ρ₂ le_rfl ()))
  have heq : restrict_series_to_option_origin Ps = h_loc_21596 * gt := by
    refine h_arg_4636 _ hq _ (analytic_of_finite_polyradius_norm h_le_7006 h_mem_767) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (optional_complex_coordinate (v ())) = ev Ps (optional_complex_coordinate (v ())) :=
      (coefficient_linear_map_3.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (optional_complex_coordinate (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually has_independent_restrictions
    filter_upwards [h1, h2, h_arg_14335, eventually_homogeneous_vanishing_bound (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast h_le_7006)]
      with v hv1 polynomial_span_condition_holds h_le_6051 h_le_755
    have h_loc_23247 : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans h_le_755.le
    rw [(eval_mul_of_convergent h_arg_1797 hy hXB h_mem_1719).2.2.2.1, h_loc_10645, witt_lift_coeff_indicator, unit_monomial_eval, ← h_loc_23247, ← eval_diagonal_series, ← hv1, polynomial_span_condition_holds]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [h_loc_23247, ← h_le_6051]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (h_loc_21596 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (none_exponent (Finsupp.single () k))
    simp [none_exponent]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, h_loc_10645, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, h_loc_10645, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← eval_zero_eq_constant_coeff, ← h_arg_14335.self_of_nhds]
    exact hg0

def extend_multi_index {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem option_multi_index_apply {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    extend_multi_index γ i o = o.elim i fun y => γ y := rfl

def power_series_slice {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (extend_multi_index γ i)

theorem finsupp_insert_injective {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => extend_multi_index γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [option_multi_index_apply] using DFunLike.congr_fun h (some y)

theorem weight_option_extend {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (extend_multi_index γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, option_multi_index_apply]

theorem monomial_option_extend {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    pow_smul_mem_filtration w (extend_multi_index γ i) = w none ^ i * pow_smul_mem_filtration (fun y => w (some y)) γ := by
  simp [pow_smul_mem_filtration, Fintype.prod_option, option_multi_index_apply]

theorem convergent_component {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ convergent_power_series (fun _ => ρ)) (i : ℕ) : power_series_slice R i ∈ convergent_power_series (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * polyradius_norm (fun _ => ρ) (power_series_slice R i) ≤ polyradius_norm (fun _ => ρ) R := by
    unfold polyradius_norm
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (finsupp_insert_injective (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [weight_option_extend] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [power_series_coeff_eq_apply, power_series_slice]; ring
  have h2 : polyradius_norm (fun _ => ρ) (power_series_slice R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact lt_top_of_mul_lt_top h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem has_sum_of_finite_slices {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (power_series_slice R i) • pow_smul_mem_filtration (fun y => w (some y)) γ)
      (ev (power_series_slice R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (power_series_slice R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • pow_smul_mem_filtration w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (power_series_slice R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (finsupp_insert_injective (Y := Y) i).hasSum_iff]
    · have h_loc_24996 : (F i ∘ fun γ => extend_multi_index γ i) = fun γ =>
          (MvPowerSeries.coeff γ (power_series_slice R i) • pow_smul_mem_filtration (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, option_multi_index_apply, Option.elim_none, if_true, power_series_coeff_eq_apply, power_series_slice,
          monomial_option_extend, smul_eq_mul]
        ring
      rw [h_loc_24996]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [option_multi_index_apply, h]⟩ hα
      · rfl
  have szp_100 := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev eval_mv_power_series at *
  rw [← szp_100.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem analytic_finite_extension_condition (finite_type_condition_12 : section_derivative_polynomial_condition) (h_arg_4042 : section_analytic_polynomial_condition) (h_arg_4519 : analytic_section_polynomial_condition) (h_arg_1797 : mv_power_series_eval_algebra_laws) (h_loc_22625 : analytic_at_zero_iff_eventually_power_series) (h_arg_4636 : analytic_series_eq_of_eventually_eq)
    (h_arg_10861 : analytic_polynomial_family) : AnalyticFieldExtensions_1.F.analytic_division_with_remainder := by
  intro Y _ P μ hP h_loc_11950 f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (h_loc_22625 _ P).mp hP
  obtain ⟨fs, pairing_sub_left, hfe⟩ := (h_loc_22625 _ f).mp hf
  obtain ⟨hk, hμ⟩ := analytic_series_axis_criterion h_arg_4042 h_arg_4519 h_arg_1797 h_loc_22625 h_arg_4636 P μ Ps hPs hPe hP h_loc_11950
  obtain ⟨h, hh, hR⟩ := h_arg_10861 Y Ps μ hPs hk hμ fs pairing_sub_left
  obtain ⟨ρ, hρ, h_arg_963⟩ := exists_common_radius_of_analytic h_arg_4519 ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have h_loc_24806 : Ps ∈ convergent_power_series (fun _ => ρ) := by show polyradius_norm _ _ < ⊤; simpa using h_arg_963 ρ le_rfl 0
  have hfB : fs ∈ convergent_power_series (fun _ => ρ) := by show polyradius_norm _ _ < ⊤; simpa using h_arg_963 ρ le_rfl 1
  have h_loc_16671 : h ∈ convergent_power_series (fun _ => ρ) := by show polyradius_norm _ _ < ⊤; simpa using h_arg_963 ρ le_rfl 2
  set R := fs - h * Ps with h_loc_18331
  have h_mem_8 : h * Ps ∈ convergent_power_series (fun _ => ρ) := mul_mem_homogeneous_relation h_arg_4042 h_loc_16671 h_loc_24806
  have h_loc_13832 : R ∈ convergent_power_series (fun _ => ρ) := power_series_sub_mem finite_type_condition_12 hfB h_mem_8
  refine ⟨ev h, fun i => ev (power_series_slice R i), analytic_at_eval_two_witt_period h_loc_22625 hh,
    fun i => analytic_at_eval_two_witt_period h_loc_22625 (analytic_of_finite_polyradius_norm hρ (convergent_component hρ R h_loc_13832 i)), ?_⟩
  filter_upwards [hPe, hfe, eventually_homogeneous_vanishing_bound (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 exists_norm_reduction h_le_4175
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans h_le_4175.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have h_mem_1416 := has_sum_of_finite_slices μ R hR w
    (fun i => (eval_mul_of_convergent h_arg_1797 hy' (convergent_component hρ R h_loc_13832 i) (convergent_component hρ R h_loc_13832 i)).1)
  have h_loc_549 : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [exists_norm_reduction, h_loc_549, (eval_mul_of_convergent h_arg_1797 hy h_loc_13832 h_mem_8).2.2.1, (eval_mul_of_convergent h_arg_1797 hy h_loc_16671 h_loc_24806).2.2.2.1, h_mem_1416, hw1]
  ring

theorem analytic_comp_linear_at_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (log_height_add_le_of_finrank_le : ∀ x y, L (x + y) = L x + L y) (aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using aeval_smul_of_homogeneous_2 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (complex_linear_map_regularity L log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 0)

theorem polyradius_norm_slice_lt_top (finite_index_condition_46 : analytic_polynomial_hypothesis_7) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : polyradius_norm (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    polyradius_norm (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := finite_index_condition_46 Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : polyradius_norm (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ polyradius_norm (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => polyradius_norm (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact lt_top_of_mul_lt_top (lt_of_le_of_lt h1 hf) (constant_weight_ne_zero hδ β)

theorem paired_index_inl {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    paired_residue_index γ β (Sum.inl a) = γ a := by
  simp [paired_residue_index, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem paired_residue_index_inr {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    paired_residue_index γ β (Sum.inr x) = β x := by
  simp [paired_residue_index, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem sum_finsupp_fst_apply {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem sum_finsupp_inr {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem nested_right_finsupp_apply {Y R NilpotentPeriodMap : Type} (γ : Y ⊕ (R ⊕ NilpotentPeriodMap) →₀ ℕ) (j : NilpotentPeriodMap) :
    period_exponent_projection γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [period_exponent_projection, sum_finsupp_inr]

open Classical in
theorem slice_power_series_inl {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (power_series_inl (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, power_series_inl, paired_residue_index, power_series_coeff_eq_apply, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem polyradius_norm_inl (finite_index_condition_46 : analytic_polynomial_hypothesis_7) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : polyradius_norm (fun _ => δ) (power_series_inl (X := X) a) = polyradius_norm (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := finite_index_condition_46 Λ X (fun _ => δ) (fun _ => δ) (power_series_inl (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [slice_power_series_inl, wt]
  · intro b hb; simp [slice_power_series_inl, hb, polyradius_norm_zero]

theorem monomial_eq_pow_product {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : AnalyticFieldExtensions_1.F.mono v α = pow_smul_mem_filtration v α := by
  unfold AnalyticFieldExtensions_1.F.mono pow_smul_mem_filtration
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem finsupp_monomial_expansion {I NilpotentPeriodMap : Type} [Fintype I] [Fintype NilpotentPeriodMap] (t : I → ℂ) (ν : NilpotentPeriodMap → ℂ)
    (β : I ⊕ NilpotentPeriodMap →₀ ℕ) :
    pow_smul_mem_filtration (Sum.elim t ν) β = AnalyticFieldExtensions_1.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      AnalyticFieldExtensions_1.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [monomial_eq_pow_product, monomial_eq_pow_product]
  simp only [pow_smul_mem_filtration, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, sum_finsupp_fst_apply, sum_finsupp_inr]

theorem ev_right_monomial {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (right_monomial_series (Λ := Λ) β) (Sum.elim l x) = pow_smul_mem_filtration x β := by
  unfold right_monomial_series
  rw [witt_lift_coeff_indicator]
  simp [pow_smul_mem_filtration, Fintype.prod_sum_type, paired_index_inl, paired_residue_index_inr]

theorem polyradius_norm_right_monomial {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    polyradius_norm (fun _ => δ) (right_monomial_series (Λ := Λ) β) < ⊤ := by
  unfold right_monomial_series
  rw [polyradius_norm_monomial_one]; exact lt_top_iff_ne_top.mpr (norm_weight_ne_top _ _)

theorem equiv_map_domain_symm_apply {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem weight_equiv_map_domain {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem polyradius_norm_reindex {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : polyradius_norm (fun _ => δ) (reindex_power_series_1 e f) = polyradius_norm (fun _ => δ) f := by
  unfold polyradius_norm
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, weight_equiv_map_domain]
  simp only [power_series_coeff_eq_apply, reindex_power_series_1, equiv_map_domain_symm_apply]

def sum_shuffle_equiv (Λ I R NilpotentPeriodMap : Type) : (Λ ⊕ I) ⊕ (R ⊕ NilpotentPeriodMap) ≃ (Λ ⊕ R) ⊕ (I ⊕ NilpotentPeriodMap) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def scalar_tower_polynomial_comparison {Λ R I NilpotentPeriodMap : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ NilpotentPeriodMap) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def split_left_coordinates {Λ I NilpotentPeriodMap : Type} (v : (Λ ⊕ I) ⊕ NilpotentPeriodMap → ℂ) : (Λ → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def coefficientNorm_1 {Λ R I NilpotentPeriodMap : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ)) : (Λ ⊕ I) ⊕ NilpotentPeriodMap → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem finite_analytic_polynomial_criterion (finite_type_condition_12 : section_derivative_polynomial_condition) (h_arg_4042 : section_analytic_polynomial_condition) (h_arg_4519 : analytic_section_polynomial_condition) (h_arg_1797 : mv_power_series_eval_algebra_laws) (h_loc_22625 : analytic_at_zero_iff_eventually_power_series) (finite_index_condition_46 : analytic_polynomial_hypothesis_7)
    (h_arg_10923 : power_series_evaluation_compatibility_1) (h_le_1064 : analytic_slice_decomposition) (h_loc_21539 : analytic_section_polynomial_bound) : AnalyticFieldExtensions_1.F.finite_monomial_expansion := by
  intro Λ I NilpotentPeriodMap _ _ _ ℓ lt hlt log_height_add_le_of_finrank_le h0 κ
  classical
  obtain ⟨r, β, β', hββ', h_arg_10451⟩ := h_loc_21539 (Λ ⊕ I) NilpotentPeriodMap ℓ lt hlt log_height_add_le_of_finrank_le h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have h_analytic_55 : AnalyticAt ℂ (fun v => Φ (split_left_coordinates v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := split_left_coordinates) (x := 0) hΦ
      (complex_linear_map_regularity (split_left_coordinates (Λ := Λ) (I := I) (NilpotentPeriodMap := NilpotentPeriodMap)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨h_arg_9185, hΦs, h_loc_7179⟩ := (h_loc_22625 _ _).mp h_analytic_55
  obtain ⟨h_arg_6216, h_arg_12718, h_arg_14631, h_arg_7238, h_arg_10015, h_arg_12854, curve_critical_locus_bound, heval⟩ := h_arg_10451 h_arg_9185 hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ NilpotentPeriodMap)) ℂ := reindex_power_series_1 (sum_shuffle_equiv Λ I (Fin r) NilpotentPeriodMap) h_arg_6216 with hΨ
  have h_mem_1254 : Ψ ∈ analytic_power_series _ := by
    obtain ⟨δ, hδ, h_arg_6301⟩ := exists_common_radius_of_analytic h_arg_4519 (fun _ : Unit => h_arg_6216) (fun _ => h_arg_12718)
    exact analytic_of_finite_polyradius_norm hδ (by rw [hΨ, polyradius_norm_reindex]; exact h_arg_6301 δ le_rfl ())
  obtain ⟨A, U, hA, hU, h_mem_1416⟩ := h_le_1064 (Λ ⊕ Fin r) (I ⊕ NilpotentPeriodMap) Ψ h_mem_1254
  obtain ⟨δ, hδ, h_arg_6301⟩ := exists_common_radius_of_analytic h_arg_4519
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact h_mem_1254
      · exact (hU b.1 b.2).1)
  have h_mem_408 : Ψ ∈ convergent_power_series (fun _ => δ) := h_arg_6301 δ le_rfl none
  have h_loc_2730 : ∀ b ∈ A, U b ∈ convergent_power_series (fun _ => δ) := fun b hb => h_arg_6301 δ le_rfl (some ⟨b, hb⟩)
  have h_mem_1810 : ∀ b, slice Ψ b ∈ convergent_power_series (fun _ => δ) := fun b => polyradius_norm_slice_lt_top finite_index_condition_46 hδ Ψ h_mem_408 b
  have h_loc_21511 : ∀ b, power_series_inl (X := I ⊕ NilpotentPeriodMap) (slice Ψ b) ∈ convergent_power_series (fun _ => δ) := fun b => by
    show polyradius_norm _ _ < ⊤; rw [polyradius_norm_inl finite_index_condition_46]; exact h_mem_1810 b
  have h_loc_20410 : ∀ b : I ⊕ NilpotentPeriodMap →₀ ℕ, right_monomial_series (Λ := Λ ⊕ Fin r) b ∈ convergent_power_series (fun _ => δ) :=
    fun b => polyradius_norm_right_monomial δ b
  have h_mem_500 : ∀ b ∈ A, power_series_inl (X := I ⊕ NilpotentPeriodMap) (slice Ψ b) * right_monomial_series b * U b ∈ convergent_power_series (fun _ => δ) :=
    fun b hb => mul_mem_homogeneous_relation h_arg_4042 (mul_mem_homogeneous_relation h_arg_4042 (h_loc_21511 b) (h_loc_20410 b)) (h_loc_2730 b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (scalar_tower_polynomial_comparison w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms, rfl⟩ := hx
    obtain ⟨definable_formula_exists_arrays, rat_norm_inv_two_le_one, rfl⟩ := hy
    obtain ⟨evr_100, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp tangent_size_one_of_height_axioms)
    obtain ⟨blm_100, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp rat_norm_inv_two_le_one)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ NilpotentPeriodMap) →₀ ℕ, MvPowerSeries.coeff γ h_arg_6216 ≠ 0 ∧
        period_exponent_projection γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have eva_108 := hA b hb
      obtain ⟨h_ne_zero_397, h_ne_zero_669⟩ : ∃ h_ne_zero_397, slice Ψ b h_ne_zero_397 ≠ 0 := by
        by_contra hc; push Not at hc; exact eva_108 (funext hc)
      refine ⟨Finsupp.equivMapDomain (sum_shuffle_equiv Λ I (Fin r) NilpotentPeriodMap).symm (paired_residue_index h_ne_zero_397 b), h_ne_zero_669, ?_⟩
      ext j
      rw [nested_right_finsupp_apply, sum_finsupp_inr, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact paired_residue_index_inr h_ne_zero_397 b (Sum.inr j)
    obtain ⟨h_mem_1711, h1, e1⟩ := hnz evr_100 hb1
    obtain ⟨h_loc_19751, h2, e2⟩ := hnz blm_100 hb2
    rw [← e1, ← e2] at hxy ⊢
    exact h_arg_14631 h_mem_1711 h_loc_19751 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨analytic_comp_linear_at_zero (analytic_at_eval_two_witt_period h_loc_22625 (analytic_of_finite_polyradius_norm hδ (h_mem_1810 b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      analytic_comp_linear_at_zero (analytic_at_eval_two_witt_period h_loc_22625 (hU b hb).1) scalar_tower_polynomial_comparison
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : scalar_tower_polynomial_comparison (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (scalar_tower_polynomial_comparison 0) = 1
    rw [hc0, eval_zero_eq_constant_coeff]
    have h1 : MvPowerSeries.coeff (paired_residue_index 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ NilpotentPeriodMap)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : paired_residue_index (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ NilpotentPeriodMap →₀ ℕ) = 0 := by simp [paired_residue_index]
    rw [hs0] at h1
    rw [h1]; simp
  · have coefficient_norm_4 : Tendsto (coefficientNorm_1 (Λ := Λ) (R := Fin r) (I := I) (NilpotentPeriodMap := NilpotentPeriodMap)) (𝓝 0) (𝓝 0) :=
      tendsto_of_step_convergence _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have h_lt_42 := coefficient_norm_4.eventually h_loc_7179
    have hε : 0 < min (min (h_arg_7238 : ℝ) ((h_arg_7238 : ℝ) ^ curve_critical_locus_bound)) (δ : ℝ) := by
      have : (0 : ℝ) < h_arg_7238 := by exact_mod_cast h_arg_10015
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [h_lt_42, eventually_homogeneous_vanishing_bound (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (NilpotentPeriodMap → ℂ)) _ hε]
      with w hw1 exists_norm_reduction hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have power_growth_estimate_of_le_pow : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have polynomial_bound_by_sixth_power : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have eight_mul_sq_le_add_three_cube : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < h_arg_7238 :=
      lt_of_lt_of_le exists_norm_reduction ((min_le_left _ _).trans (min_le_left _ _))
    have par_101 : ‖(a, l, t, ν)‖ < (h_arg_7238 : ℝ) ^ curve_critical_locus_bound :=
      lt_of_lt_of_le exists_norm_reduction ((min_le_left _ _).trans (min_le_right _ _))
    have thr_100 : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le exists_norm_reduction (min_le_right _ _)
    have h_loc_9582 := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans polynomial_bound_by_sixth_power) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans eight_mul_sq_le_add_three_cube) hm1)
      (fun i => ((norm_le_pi_norm l i).trans power_growth_estimate_of_le_pow).trans par_101.le)
      (fun i => by rw [← monomial_eq_pow_product, ← monomial_eq_pow_product]; exact hrel i)
    have h_mem_2216 : ∀ k, ‖scalar_tower_polynomial_comparison (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans thr_100.le
      · exact ((norm_le_pi_norm l i).trans power_growth_estimate_of_le_pow).trans thr_100.le
      · exact ((norm_le_pi_norm t i).trans polynomial_bound_by_sixth_power).trans thr_100.le
      · exact ((norm_le_pi_norm ν i).trans eight_mul_sq_le_add_three_cube).trans thr_100.le
    have h_loc_21379 : ev Ψ (scalar_tower_polynomial_comparison (a, l, t, ν)) = ev h_arg_6216 (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, h_arg_10923.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have h_loc_24119 : ev Ψ (scalar_tower_polynomial_comparison (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        pow_smul_mem_filtration (Sum.elim t ν) b * ev (U b) (scalar_tower_polynomial_comparison (a, l, t, ν)) := by
      conv_lhs => rw [h_mem_1416]
      rw [ev_finset_sum finite_type_condition_12 h_arg_1797 h_mem_2216 A (fun b => power_series_inl (X := I ⊕ NilpotentPeriodMap) (slice Ψ b) * right_monomial_series b * U b)
        h_mem_500]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(eval_mul_of_convergent h_arg_1797 h_mem_2216 (mul_mem_homogeneous_relation h_arg_4042 (h_loc_21511 b) (h_loc_20410 b)) (h_loc_2730 b hb)).2.2.2.1,
        (eval_mul_of_convergent h_arg_1797 h_mem_2216 (h_loc_21511 b) (h_loc_20410 b)).2.2.2.1]
      congr 2
      · exact h_arg_10923.2.1 (Λ ⊕ Fin r) (I ⊕ NilpotentPeriodMap) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact ev_right_monomial b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have h_loc_3062 : Φ (a, t, ν) = ev h_arg_9185 (Sum.elim (Sum.elim a t) ν) := hw1
    rw [h_loc_3062, ← h_loc_9582, ← h_loc_21379, h_loc_24119]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, finsupp_monomial_expansion]
    ring

end

end AnalyticFieldExtensions_1.B.AnalyticNeighborhood_1

namespace AnalyticFieldExtensions_1.B

theorem analytic_image_condition_1 : AnalyticFieldExtensions_1.B.analytic_image_condition_3 := by
  intro finite_type_condition_12 h_arg_4042 h_arg_4519 h_arg_3428 h_arg_1797 h_loc_22625 h_arg_4636 finite_index_condition_13 finite_index_condition_46 h_arg_4711 h_arg_10923 h_arg_8447 h_arg_10436 h_arg_10861 h_arg_4602 h_arg_7496 h_le_1064 h_loc_21539
    h_arg_10880 h_arg_10208
  exact ⟨AnalyticNeighborhood_1.analytic_finite_extension_condition finite_type_condition_12 h_arg_4042 h_arg_4519 h_arg_1797 h_loc_22625 h_arg_4636 h_arg_10861,
    AnalyticNeighborhood_1.finite_analytic_polynomial_criterion finite_type_condition_12 h_arg_4042 h_arg_4519 h_arg_1797 h_loc_22625 finite_index_condition_46 h_arg_10923 h_le_1064 h_loc_21539,
    AnalyticNeighborhood_1.analytic_specialization_criterion finite_type_condition_12 h_arg_4519 h_arg_1797 h_loc_22625 finite_index_condition_13 finite_index_condition_46 h_arg_10923, AnalyticNeighborhood_1.analytic_matrix_of_scalar_extension h_arg_10880, h_arg_10208⟩

end AnalyticFieldExtensions_1.B
