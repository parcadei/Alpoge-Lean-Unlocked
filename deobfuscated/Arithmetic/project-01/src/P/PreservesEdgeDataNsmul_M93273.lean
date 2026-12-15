import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix NumberField Height Module ComplexTorusAction

namespace dedekind_integrality_condition_17

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ}

theorem period_condition_nat_scale {r : ℕ} {F : V (Fin g) → ℂ} (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F) (ν : ℕ) :
    period_function_condition_1 X.Ω X.lattice ((r * ν) ^ 2) fun x => F ((ν : ℝ) • x) := by
  have e : (((r * ν) ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 * ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨e ▸ differentiable_germ_smul h.1 _, fun l hl => by rw [e, scaling_identity, ← reindex_nsmul_1, h.2 _ (nsmul_mem hl ν)]⟩

theorem paired_label_nat_smul {σ : Γ} {a : V (Fin g)} (h : X.paired_label_condition σ a a) {ν : ℕ} (finset_spec : ν ≠ 0) :
    X.paired_label_condition σ (ν • a) (ν • a) := by
  intro r r₀ hr
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := h (r * ν) (mul_ne_zero r₀ finset_spec) (hr.mul_right ν)
  refine ⟨κ, infinite_place_bounds_1, fun F F' hF hF' c => ?_⟩
  have c' : galois_period_compatibility σ.1 (X.action σ) (fun x => F ((ν : ℝ) • x)) fun x => F' ((ν : ℝ) • x) := by
    simpa only [Nat.cast_one, div_one] using c.eval_weighted_homogeneous_scale ν one_ne_zero
  have := e _ _ (period_condition_nat_scale hF ν) (period_condition_nat_scale hF' ν) c'
  simpa only [Nat.cast_smul_eq_nsmul] using this

theorem preserves_edge_data_nsmul {a : V (Fin g)} (h : X.preserves_edge_data a) {ν : ℕ} (finset_spec : ν ≠ 0) : X.preserves_edge_data (ν • a) :=
  fun σ => paired_label_nat_smul (h σ) finset_spec

theorem preserves_edge_data_of_nsmul_mod_period (hU : ideal_class_condition_4) {a a' : V (Fin g)} (h : X.preserves_edge_data a) {ν : ℕ} (finset_spec : ν ≠ 0)
    (hp : ν • a - a' ∈ X.period_subgroup_locus) : X.preserves_edge_data a' := fun σ => by
  have m : a' - ν • a ∈ X.period_subgroup_locus := by rw [← neg_sub]; exact neg_mem hp
  exact ((hU g k Γ X σ).1 _ _ a' a' (paired_label_nat_smul (h σ) finset_spec) m).2 m

theorem etale_presentation_add_period {r : ℕ} {ι L : Type} [Field L] {G : ι → V (Fin g) → ℂ}
    (hG : ∀ l, period_function_condition_1 X.Ω X.lattice (r ^ 2) (G l)) {x p : V (Fin g)} (hp : p ∈ X.period_subgroup_locus)
    {i : L →+* ℂ} {y : ι → L} (h : is_etale_polynomial_presentation i y (G · x)) : is_etale_polynomial_presentation i y (G · (x + p)) := by
  obtain ⟨l, hl, rfl⟩ := ComplexTorusAction.mem_period_lattice_iff.1 hp
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := h
  obtain ⟨c, c₀, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ m, G m x = c * G m (x + chain_of_injective_reindexing l) := by
    refine ⟨ex (((r ^ 2 : ℕ) : ℝ) * sym (chain_of_injective_reindexing l) x), AdjointGeneratingTriple.ex_pow_succ_ne_zero _, fun m => ?_⟩
    have t := congrFun ((hG m).2 l hl) x
    rw [trdeg_of_independent_coordinate_polynomials] at t
    exact t.symm
  refine ⟨c⁻¹ * κ, mul_ne_zero (inv_ne_zero c₀) infinite_place_bounds_1, funext fun m => ?_⟩
  have e' := congrFun e m
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at e' ⊢
  rw [hc m] at e'
  rw [mul_assoc, ← e', ← mul_assoc, inv_mul_cancel₀ c₀, one_mul]

theorem eventually_le_mul_sq (c : ℝ) {K : ℝ} (K₀ : 0 < K) : ∀ᶠ j : ℕ in Filter.atTop, c ≤ K * (j : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / K)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with j hj
  have h1 : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have h2 : c ≤ K * N := by rw [div_le_iff₀ K₀] at hN; linarith
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc c ≤ K * N := h2
    _ ≤ K * j := by gcongr; linarith
    _ ≤ K * j ^ 2 := by gcongr

theorem theta_growth_rate_nonneg (hC : operator_matrix_transport_and_adjoint) {a : V (Fin g)} {η : ℝ} (ha : X.preserves_edge_data a) {r : ℕ} {ι : Type} [Fintype ι]
    {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.EvenThetaFamily r F) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : local_function_family_bound F a (r ^ 2 * η)) : 0 ≤ η := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r r ι ι F F hΓ hF hF hz
  by_contra! hη
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have ε₀ : 0 < -(r ^ 2 * η) / 2 := by nlinarith
  obtain ⟨j, hj, j₁⟩ := ((hg _ ε₀).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨x, -, hx, -, -⟩ := hc (j • a) (preserves_edge_data_nsmul ha (by omega))
  have b := hj L i x hx
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast j₁
  have n : (r ^ 2 * η + -(r ^ 2 * η) / 2) * (j : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have := mul_neg_of_pos_of_neg d₀ n
  linarith [logHeight_nonneg x]

theorem theta_growth_transfer (hH : ideal_norm_condition_3) (hC : operator_matrix_transport_and_adjoint) {a : V (Fin g)} {η : ℝ} (ha : X.preserves_edge_data a)
    {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ}
    (hΓ : Γ.index ≠ 0) (hF : X.EvenThetaFamily r F) (hG : X.EvenThetaFamily s G) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : local_function_family_bound F a (r ^ 2 * η)) : local_function_family_bound G a (s ^ 2 * η) := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r s ι κ F G hΓ hF hG hz
  intro ε ε₀
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have s₀ : (0 : ℝ) < s ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hG.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have δ₀ : 0 < r ^ 2 * ε / (2 * s ^ 2) := by positivity
  have K₀ : 0 < r ^ 2 * finrank ℚ L * (ε / 2) := by positivity
  filter_upwards [hg _ δ₀, eventually_le_mul_sq c K₀, Filter.eventually_ge_atTop 1] with j hj hb j₁ L' _ _ i' y' hy'
  obtain ⟨x, y, hx, hy, hxy⟩ := hc (j • a) (preserves_edge_data_nsmul ha (by omega))
  have e := hH κ L L' i i' (G · (j • a)) y y' hy hy'
  have uniform_arithmetic_bounds := hj L i x hx
  have h_le_8547 : r ^ 2 * logHeight y ≤ r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) :=
    calc r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c := hxy
      _ ≤ s ^ 2 * (finrank ℚ L * ((r ^ 2 * η + r ^ 2 * ε / (2 * s ^ 2)) * j ^ 2)) +
          r ^ 2 * finrank ℚ L * (ε / 2) * j ^ 2 := by gcongr
      _ = r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) := by
        have s₁ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne_zero
        field_simp
        ring
  have h_loc_3242 := le_of_mul_le_mul_left h_le_8547 r₀
  have h_loc_7605 : (0 : ℝ) < finrank ℚ L' := Nat.cast_pos.2 finrank_pos
  have : logHeight y' / finrank ℚ L' ≤ (s ^ 2 * η + ε) * j ^ 2 := by
    rw [← e, div_le_iff₀ d₀]
    linarith
  rw [div_le_iff₀ h_loc_7605] at this
  linarith

theorem height_condition_of_theta_growth (hH : ideal_norm_condition_3) (hC : operator_matrix_transport_and_adjoint) {a : V (Fin g)} {η : ℝ} (ha : X.preserves_edge_data a) {r : ℕ}
    {ι : Type} [Fintype ι] {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.EvenThetaFamily r F)
    (hz : ∀ x, ∃ l, F l x ≠ 0) (hg : local_function_family_bound F a (r ^ 2 * η)) : X.period_value_model_condition a η :=
  ⟨theta_growth_rate_nonneg hC ha hΓ hF hz hg, fun _ _ _ _ hG => theta_growth_transfer hH hC ha hΓ hF hG hz hg⟩

theorem height_nsmul_mod_period {a a' : V (Fin g)} {η : ℝ} {ν : ℕ} (finset_spec : ν ≠ 0) (hp : ν • a - a' ∈ X.period_subgroup_locus)
    (h : X.period_value_model_condition a η) : X.period_value_model_condition a' (ν ^ 2 * η) := by
  have v₀ : (0 : ℝ) < ν ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero finset_spec)) 2
  refine ⟨mul_nonneg v₀.le h.1, fun r ι _ G hG ε ε₀ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2 r ι G hG (ε / ν ^ 2) (div_pos ε₀ v₀))
  refine Filter.eventually_atTop.2 ⟨N, fun j hj L _ _ i y hy => ?_⟩
  have h_le_3842 : N ≤ j * ν := le_trans hj (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero finset_spec))
  have e : j • a' + j • (ν • a - a') = (j * ν) • a := by rw [← smul_add, add_sub_cancel, mul_smul]
  have := hN _ h_le_3842 L i y (e ▸ etale_presentation_add_period hG.form (nsmul_mem hp j) hy)
  calc logHeight y ≤ finrank ℚ L * ((r ^ 2 * η + ε / ν ^ 2) * ((j * ν : ℕ) : ℝ) ^ 2) := this
    _ = finrank ℚ L * ((r ^ 2 * (ν ^ 2 * η) + ε) * j ^ 2) := by push_cast; field_simp

end dedekind_integrality_condition_17

open dedekind_integrality_condition_17 in
theorem number_field_matrix_of_submodule : ideal_class_condition_4 → ideal_norm_condition_3 → operator_matrix_transport_and_adjoint → dedekind_integrality_condition_17 := by
  intro hU hH hC g k Γ X a η ha
  exact ⟨fun _ _ _ _ hΓ hF hz hg => height_condition_of_theta_growth hH hC ha hΓ hF hz hg,
    fun _ _ finset_spec hp => ⟨preserves_edge_data_of_nsmul_mod_period hU ha finset_spec hp, height_nsmul_mod_period finset_spec hp⟩⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
