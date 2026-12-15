module
public import P.PairedThetaEvaluationApproximation_M06785

noncomputable section

namespace w_arith.AbelianHeights_1

open Filter Topology

variable {g : ℕ}

private def homogeneous_point_coordinates (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma continuous_centered_coordinates (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (homogeneous_point_coordinates τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [homogeneous_point_coordinates, h, ↓reduceIte]
    fun_prop
  · simp only [homogeneous_point_coordinates, h, ↓reduceIte]
    fun_prop

private lemma centered_coordinates_self (τ₀ : Matrix (Fin g) (Fin g) ℂ) : homogeneous_point_coordinates τ₀ τ₀ = 0 := by
  funext p
  simp [homogeneous_point_coordinates]

private lemma upper_triangle_centered_inverse {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : upper_triangular_deformation τ₀ (homogeneous_point_coordinates τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with h_arg_1973
  suffices hs : ∑ p, homogeneous_point_coordinates τ₀ τ p • upper_triangular_basis_matrix p = D by
    rw [upper_triangular_deformation, hs, h_arg_1973, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, upper_triangular_basis_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [homogeneous_point_coordinates, hij.ne, hij.ne', h_arg_1973]
    · rintro ⟨⟨a, b⟩, hab⟩ - eva_108
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) eva_108
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [homogeneous_point_coordinates, h_arg_1973]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - eva_108
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) eva_108
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [homogeneous_point_coordinates, hij.ne, hij.ne', h_arg_1973]
      simpa [h_arg_1973, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - eva_108
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) eva_108
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma fderiv_partial_left {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma differentiable_on_period_map (hsmooth : mv_polynomial_elimination_hypothesis) (g M : ℕ)
    (I : Option (Fin g) → Der_100 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => period_frame_value M p.1 p.2 I)
      {p | Siegel_1 p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : Siegel_1 τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((upper_triangular_indices g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with h_arg_1752
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (upper_triangular_indices g → ℂ) × (Fin g → ℂ) :=
    fun q => (homogeneous_point_coordinates τ₀ q.1, q.2) with h_arg_2180
  have hΦ : Continuous Φ := (continuous_centered_coordinates τ₀).comp continuous_fst |>.prodMk continuous_snd
  have h_mem_2415 : Φ (τ₀, z₀) ∈ U := by
    simp [h_arg_2180, h_arg_1752, centered_coordinates_self, hε]
  have h_mem_1735 : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds h_mem_2415
  set F : Der_100 g M → (upper_triangular_indices g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => the_102 M (upper_triangular_deformation τ₀ p.1) p.2 c with h_loc_13165
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (upper_triangular_indices g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with h_loc_7129
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (upper_triangular_indices g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt h_mem_1735).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt h_mem_1735).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel_1 p.1}] (τ₀, z₀),
      period_frame_value M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds h_mem_1735)] with q hq h_mem_2319
    obtain ⟨τ, z⟩ := q
    have hτ : Siegel_1 τ := hq
    have h_loc_84 : upper_triangular_deformation τ₀ (homogeneous_point_coordinates τ₀ τ) = τ := upper_triangle_centered_inverse h₀.1 hτ.1
    simp only [h_loc_7129, period_frame_value]
    congr 1
    ext s t
    cases t with
    | none => simp [h_loc_13165, h_arg_2180, h_loc_84]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds h_mem_2319)
      have := fderiv_partial_left hd
      simp only [Matrix.of_apply, Option.elim_some, h_arg_2180]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [h_loc_13165, h_loc_84]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def theta_derivation_value (M : ℕ) (I : Option (Fin g) → Der_100 g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (period_frame_value M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma paired_theta_eq_imp_power_eq {M : ℕ} (I : Option (Fin g) → Der_100 g M)
    (intermediate_field_valuation_condition_holds_3 : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel_1 τ₁ → Siegel_1 τ₂ →
      paired_theta_evaluation M τ₁ z₁ s₁ t₁ = paired_theta_evaluation M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * period_frame_value M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * period_frame_value M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : Siegel_1 p.1) :
    theta_coordinate_expression M I (paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2) = theta_derivation_value M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel_1 p'.1 ∧ paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        paired_theta_evaluation M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [theta_coordinate_expression, dite_eq_left_of_eq_true (eq_true h), theta_derivation_value, ← mul_div_assoc,
    ← mul_div_assoc, intermediate_field_valuation_condition_holds_3 _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma differentiable_on_period_coordinates (hsmooth : mv_polynomial_elimination_hypothesis) {M : ℕ}
    (I : Option (Fin g) → Der_100 g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      theta_derivation_value M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | Siegel_1 (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | Siegel_1 (Matrix.of w.1)} {p | Siegel_1 p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      period_frame_value M (Matrix.of w.1) w.2.1 I) {w | Siegel_1 (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => period_frame_value M p.1 p.2 I)
      (differentiable_on_period_map hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold theta_derivation_value
  exact h2.continuousOn.mul (h1.div_const _)

private def small_range_specialization {M : ℕ} (a c : ℂ) (y : Der_100 g M ⊕ Der_100 g M → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma continuous_small_remainder {M : ℕ} (a c : ℂ) :
    Continuous (small_range_specialization (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [small_range_specialization, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [small_range_specialization, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma specialize_paired_theta_evaluation {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    small_range_specialization a c (paired_theta_evaluation M τ z s t) = paired_theta_evaluation M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [small_range_specialization, paired_theta_evaluation, mul_assoc]

private lemma paired_theta_one {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    paired_theta_evaluation M τ z 1 1 = theta_coordinate_pair_1 M τ z := by
  funext k
  cases k <;> simp [paired_theta_evaluation, theta_coordinate_pair_1, period_coordinate_value]

private lemma scale_ne_zero_of_eval_ne_zero {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
      MvPolynomial.eval (fun c => paired_theta_evaluation M τ z s r (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, eva_108⟩ := h
  have house_zero_2 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn house_zero_2
  apply eva_108
  simp only [rank_condition_polynomial_1, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [paired_theta_evaluation])

public theorem finite_continuity_of_matrix_conditions (intermediate_field_valuation_condition_holds_3 : scaled_frame_eq_of_paired_theta_eval_eq)
    (hsmooth : mv_polynomial_elimination_hypothesis) (himage : period_frame_polynomial_span_condition)
    (h_loc_19040 : paired_theta_evaluation_approximation) : continuous_polynomial_family := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := intermediate_field_valuation_condition_holds_3 g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, h_loc_4806, h₃⟩ := h_loc_19040 g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have h_loc_11535 := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have h_loc_2658 := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have h_loc_20730 := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, h_loc_24338⟩ := h_loc_2658 x hx.1 hx.2.1 hx.2.2
  have hx' : x = paired_theta_evaluation M τ z s r := h_loc_24338
  have hs : s ≠ 0 := scale_ne_zero_of_eval_ne_zero (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [paired_theta_evaluation, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, the_102 M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, h_loc_2409⟩ := Metric.continuousWithinAt_iff.1
    (differentiable_on_period_coordinates hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with h_arg_3884
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have h_lt_263 : ‖s‖ * ε < δ := by
    rw [h_arg_3884, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [h_arg_3884, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, h_loc_3550⟩ := h_loc_20730 τ z hτ hθ ε hε
  have h_loc_15028 : small_range_specialization s⁻¹ r⁻¹ x = theta_coordinate_pair_1 M τ z := by
    rw [hx', specialize_paired_theta_evaluation, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, paired_theta_one]
  have hpre : small_range_specialization s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (continuous_small_remainder s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [h_loc_15028])
  obtain ⟨δ', prime_measure_eq_3, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', prime_measure_eq_3, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, h_loc_19086⟩ := h_loc_2658 y hy.1 hy.2.1 hy.2.2
  have hy' : y = paired_theta_evaluation M τ' z' s₁ r₁ := h_loc_19086
  have h_mem_1530 : small_range_specialization s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', specialize_paired_theta_evaluation] at h_mem_1530
  obtain ⟨τ'', h_loc_21597, s', r', h_loc_20515, heq, h_loc_6168, bounded_integral_weighted_coeff, aev_102, hrc⟩ := h_loc_3550 τ' z' _ _ hτ' h_mem_1530
  have h_loc_10606 : y = paired_theta_evaluation M τ'' h_loc_21597 (s * s') (r * r') := by
    rw [← specialize_paired_theta_evaluation, heq, specialize_paired_theta_evaluation, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [h_loc_10606, hx', paired_theta_eq_imp_power_eq I h_loc_11535 (τ'', h_loc_21597, s * s', r * r') h_loc_20515,
    paired_theta_eq_imp_power_eq I h_loc_11535 (τ, z, s, r) hτ]
  refine h_loc_2409 (x := (fun i j => τ'' i j, h_loc_21597, s * s', r * r')) h_loc_20515 ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (h_loc_6168 i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (bounded_integral_weighted_coeff j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left aev_102.le (norm_nonneg s)).trans_lt h_lt_263
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end w_arith.AbelianHeights_1
