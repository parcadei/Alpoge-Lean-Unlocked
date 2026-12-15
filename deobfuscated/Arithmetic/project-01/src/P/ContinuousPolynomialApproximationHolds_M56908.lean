module
public import P.PairedThetaEvaluation_M38560

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def rank_condition_tag : Der_100 g M ⊕ Der_100 g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def paired_polynomial_transform (a c : ℕ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ :=
  weightedHomogeneousComponent (paired_derivation_degree g M) a
    (weightedHomogeneousComponent (rank_condition_index g M) c P)

private def binary_polynomial_substitution (y : Der_100 g M ⊕ Der_100 g M → ℂ) :
    MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (rank_condition_tag i)

private lemma eval_paired_substitution (y : Der_100 g M ⊕ Der_100 g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    eval v (binary_polynomial_substitution y P) = eval (fun i => y i * v (rank_condition_tag i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [binary_polynomial_substitution]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [binary_polynomial_substitution] at hp ⊢; exact Or.inl hp

private lemma paired_theta_evaluation_eq_scale (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    paired_theta_evaluation M τ z (v 0) (v 1) = fun i => theta_coordinate_pair_1 M τ z i * v (rank_condition_tag i) := by
  funext i
  cases i <;> simp [paired_theta_evaluation, theta_coordinate_pair_1, rank_condition_tag, period_coordinate_value, mul_comm]

private lemma eval_scaled_monomial_2 (y : Der_100 g M ⊕ Der_100 g M → ℂ)
    (n : Der_100 g M ⊕ Der_100 g M →₀ ℕ) :
    binary_polynomial_substitution y (monomial n 1) =
      monomial (n.mapDomain rank_condition_tag) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [binary_polynomial_substitution]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [binary_polynomial_substitution, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma weight_map_domain_rank_tag (n : Der_100 g M ⊕ Der_100 g M →₀ ℕ) :
    n.mapDomain rank_condition_tag 0 = Finsupp.weight (paired_derivation_degree g M) n ∧
      n.mapDomain rank_condition_tag 1 = Finsupp.weight (rank_condition_index g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [rank_condition_tag, paired_derivation_degree, rank_condition_index]

private lemma weighted_component_monomial_1
    (w : Der_100 g M ⊕ Der_100 g M → ℕ) (k : ℕ) (n : Der_100 g M ⊕ Der_100 g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma coeff_eq_eval_paired_transform (y : Der_100 g M ⊕ Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (binary_polynomial_substitution y P).coeff m = eval y (paired_polynomial_transform (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain rank_condition_tag = m ↔
        Finsupp.weight (paired_derivation_degree g M) n = m 0 ∧
          Finsupp.weight (rank_condition_index g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := weight_map_domain_rank_tag (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [paired_polynomial_transform, weighted_component_monomial_1]
    conv_lhs => rw [e, map_mul, eval_scaled_monomial_2, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (rank_condition_index g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), weighted_component_monomial_1]
      by_cases h1 : Finsupp.weight (paired_derivation_degree g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, paired_polynomial_transform]

private lemma paired_transform_bihomogeneous (a c : ℕ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    is_bihomogeneous (paired_polynomial_transform a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [paired_polynomial_transform, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma scaled_polynomial_relation (y : Der_100 g M ⊕ Der_100 g M → ℂ)
    (Q A : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (rank_condition_tag i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (rank_condition_tag i)) A) (a c : ℕ) :
    eval y (paired_polynomial_transform a c Q) * W =
      κ * eval y (paired_polynomial_transform (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have exists_mvpolynomial_of_bivariate : monomial e W * binary_polynomial_substitution y Q = C κ * binary_polynomial_substitution y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v wed_100 => ?_
    have h0 : v 0 ≠ 0 := wed_100 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := wed_100 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, eval_paired_substitution, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) exists_mvpolynomial_of_bivariate
  simp only [coeff_monomial_mul, coeff_C_mul, coeff_eq_eval_paired_transform] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma paired_theta_mem_zero_locus {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    paired_theta_evaluation M τ z s t ∈ zeroLocus ℂ (rank_relation_ideal g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma eval_coordinate_substitution_1 {d : ℕ} (𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Der_100 g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : Der_100 g M ⊕ Der_100 g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.exists_embedding_tensor_retraction x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, SeparatingPolynomialData_1.exists_embedding_tensor_retraction]

private lemma exists_nonvanishing_frame_and_theta (hAn : matrix_function_bound_1) (h_loc_11407 : theta_coordinate_nonvanishing_exists)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (I : Option (Fin g) → Der_100 g M) {z : Fin g → ℂ} (hz : period_frame_value M τ z I ≠ 0) :
    ∃ z₀, period_frame_value M τ z₀ I ≠ 0 ∧ the_102 M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => period_frame_value M τ w I := by
    unfold period_frame_value
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have exi_115 : (fun w => the_102 M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have house_zero_2 := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) exi_115
  obtain ⟨w, hw⟩ := h_loc_11407 g M τ hM hτ (I none)
  exact hw (house_zero_2 (Set.mem_univ w))

private lemma paired_theta_aeval_eq (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (paired_theta_evaluation M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * theta_value_at_level M τ c)
        (fun c => t * the_102 M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [paired_theta_evaluation, period_coordinate_value]

private lemma relation_vanishes_at_paired_theta (I : Option (Fin g) → Der_100 g M)
    (q : Polynomial (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel_1 τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * theta_value_at_level M τ c)
          (fun c => (t : ℂ) * the_102 M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (period_frame_value M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : Der_100 g M ⊕ Der_100 g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (theta_coordinate_expression M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold theta_coordinate_expression
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have h_loc_16034 := paired_theta_aeval_eq (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at h_loc_16034
    rw [h_loc_16034]
    simpa using key
  · simp

private lemma paired_theta_fiber_comparison (I : Option (Fin g) → Der_100 g M)
    (hS : ∀ (I : Option (Fin g) → Der_100 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel_1 τ₁ → Siegel_1 τ₂ →
      paired_theta_evaluation M τ₁ z₁ s₁ t₁ = paired_theta_evaluation M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * period_frame_value M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * period_frame_value M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (z : Fin g → ℂ) (s t : ℂ) :
    theta_coordinate_expression M I (paired_theta_evaluation M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (period_frame_value M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel_1 p.1 ∧ paired_theta_evaluation M τ z s t = paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold theta_coordinate_expression
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem continuous_polynomial_approximation_holds : continuous_polynomial_approximation_1 := by
  intro h_loc_6384 h_mem_2400 h_arg_9446 h_loc_7162 h_arg_10089 h_loc_1639 h_loc_9444 h_loc_11407 hAn h_arg_21 h_arg_6247 g
  obtain ⟨M₁, hM₁, hF⟩ := h_loc_6384 g
  obtain ⟨M₂, hM₂, hS⟩ := h_mem_2400 g
  obtain ⟨M₃, h_loc_4806, hC⟩ := h_arg_9446 g
  obtain ⟨M₄, h_loc_2953, hG⟩ := h_loc_7162 g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos h_loc_4806 h_loc_2953)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have analytic_complexity_bound : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have valuation_bound_of_zero_free_polydisc : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, h_arg_11861, h_arg_3386⟩ := exists_nonvanishing_frame_and_theta hAn h_loc_11407 hM hτ I hz
  obtain ⟨exists_continuous_polynomial_divided_difference, 𝒢, h, hpres, hlo_168, hdisc⟩ := hG M hM analytic_complexity_bound τ z₀ hτ ⟨I none, h_arg_3386⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := h_loc_9444 g M hM
  have h_monic_5 : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have scaled_root_bound : ∀ x ∈ zeroLocus ℂ (rank_relation_ideal g M), eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (theta_coordinate_expression M I x) = 0 :=
    fun x _ _ => relation_vanishes_at_paired_theta I q hq x
  have h_loc_22808 : {x | x ∈ zeroLocus ℂ (rank_relation_ideal g M) ∧ eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0} ⊆
      derivation_coordinate_locus_1 g M := fun x hx => hlo_168 x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (theta_coordinate_expression M I) (derivation_coordinate_locus_1 g M) := hC M hM d3 I
  obtain ⟨A, B, h_le_5717, hAB⟩ :=
    h_arg_10089 _ _ h exists_continuous_polynomial_divided_difference 𝒢 hP hpres _ (theta_coordinate_expression M I) h_monic_5 scaled_root_bound (hwc.mono h_loc_22808)
  obtain ⟨A', k, hA'⟩ :=
    h_loc_1639 _ _ h exists_continuous_polynomial_divided_difference 𝒢 hP hpres _ (theta_coordinate_expression M I) A B h_monic_5 scaled_root_bound h_le_5717 hAB
  have ring_hom_ext_of_surjective_mod : ∀ x ∈ derivation_coordinate_locus_1 g M,
      eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ^ k * theta_coordinate_expression M I x = eval x A' := by
    intro x hx
    have h_loc_4054 : Continuous fun y : Der_100 g M ⊕ Der_100 g M → ℂ =>
        eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral :=
      (continuous_eval 𝒢.scaled_ball_mean_le_integral).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ^ k * theta_coordinate_expression M I y -
        eval y A') (derivation_coordinate_locus_1 g M) :=
      ((h_loc_4054.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have h_ne_zero_383 : {y | y ∈ zeroLocus ℂ (rank_relation_ideal g M) ∧ eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧
        eval y B ≠ 0} ⊆ derivation_coordinate_locus_1 g M := fun y hy => h_loc_22808 ⟨hy.1, hy.2.1⟩
    have nonvanishing_on_closed_ball_of_frequently := h_arg_21 _ _ h exists_continuous_polynomial_divided_difference 𝒢 B hP hpres h_le_5717 hx.1
    have hmem := ((hFc x hx).mono h_ne_zero_383).mem_closure_image nonvanishing_on_closed_ball_of_frequently
    have hsub : (fun y => eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ^ k * theta_coordinate_expression M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (rank_relation_ideal g M) ∧ eval (𝒢.exists_embedding_tensor_retraction y) 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ := aeval 𝒢.coord 𝒢.scaled_ball_mean_le_integral ^ k
    with hQ
  have h_loc_961 : ∀ x, eval x Q = eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ^ k := fun x => by
    rw [hQ, map_pow, eval_coordinate_substitution_1]
  have local_valuation_transfer_of_variable_family : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ' → ∀ z' : Fin g → ℂ,
      the_102 M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => theta_coordinate_pair_1 M τ' z' i * v (rank_condition_tag i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * period_frame_value M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => theta_coordinate_pair_1 M τ' z' i * v (rank_condition_tag i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← paired_theta_evaluation_eq_scale]
    obtain ⟨T, hT, hχ⟩ := h_arg_6247 g M hM valuation_bound_of_zero_free_polydisc τ' hτ'
    have hxg : paired_theta_evaluation M τ' z' (v 0) (v 1) ∈ derivation_coordinate_locus_1 g M := by
      refine ⟨paired_theta_mem_zero_locus hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [rank_condition_polynomial_1, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [paired_theta_evaluation, period_coordinate_value, h0] using hχ c hc
      · simp [paired_theta_evaluation, h1, hθ]
    have he := ring_hom_ext_of_surjective_mod _ hxg
    rw [paired_theta_fiber_comparison I (hS M hM d2) hτ'] at he
    rw [h_loc_961, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have h_ne_zero_368 : binary_polynomial_substitution (theta_coordinate_pair_1 M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [eval_paired_substitution, map_zero] at this
    simp only [mul_one] at this
    rw [h_loc_961] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h_ne_zero_368
  rw [coeff_eq_eval_paired_transform] at hm
  set a := m 0
  set c := m 1
  have h_loc_13085 := paired_transform_bihomogeneous (g := g) (M := M) a c Q
  refine ⟨paired_polynomial_transform (a + 2) (c + (g + 1)) A',
    paired_polynomial_transform a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), paired_transform_bihomogeneous _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, h_arg_11861⟩
  · convert (h_loc_13085.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [paired_derivation_degree]
  · convert (h_loc_13085.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [rank_condition_index]
  · intro τ' hτ' z'
    by_cases hθ : the_102 M τ' z' (I none) = 0
    · simp [theta_coordinate_pair_1, hθ]
    · have key := scaled_polynomial_relation (theta_coordinate_pair_1 M τ' z') Q A' (period_frame_value M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (local_valuation_transfer_of_variable_family τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, theta_coordinate_pair_1, Sum.elim_inl, Sum.elim_inr]
      simp only [theta_coordinate_pair_1] at key
      linear_combination (theta_value_at_level M τ' b ^ 2 * the_102 M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, theta_coordinate_pair_1, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ h_arg_3386)

end w_arith.AbelianHeights_1
