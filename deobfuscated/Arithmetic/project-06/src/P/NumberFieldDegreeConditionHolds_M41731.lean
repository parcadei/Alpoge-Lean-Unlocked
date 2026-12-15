module
public import P.NumberFieldPolynomialCondition_M04412
public import P.Jump_M35996
public import P.CompEvalNested_M19180
public import P.WittEvaluationSubmoduleLaws_M67324
public import P.ModularMatrixCountBound_M00111
public import P.PolynomialSpecializationBoundHolds_M61282

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial w_arith.V.SeparatingFormFamily

private theorem polynomial_bound_of_trace_and_tangent (G : ℕ → ℕ) (trace : scaled_mem_witt_evaluation_submodule G)
    (tangent_finrank_eq_trdeg_of_adjoin_eq_top : FieldTuple) : bounded_weight_etale_chart fun b => G (b + 1) + b + 1 := by
  have exists_bihomogeneous_coordinates := w_arith.V.SeparatingFormFamily.witt_evaluation_submodule_laws
  have expansion := w_arith.V.SeparatingFormFamily.modular_matrix_count_bound
  have polynomial_specialization_bound_holds := w_arith.V.SeparatingFormFamily.polynomial_specialization_bound_holds
  intro N M n k hn
  obtain ⟨E, k₁, h_loc_8860, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), ?_, hE, le_max_left _ _, ?_⟩
  · have e : N + M + n + (k + 1) = N + M + n + k + 1 := by omega
    rw [e] at h_loc_8860
    have hmax : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
    show E + max k (k₁ + 1) ≤ G (N + M + n + k + 1) + (N + M + n + k) + 1
    omega
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM exists_unique_adic_variable_lift hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine tangent_finrank_eq_trdeg_of_adjoin_eq_top γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β AnalyticActionHypotheses c' hinj hD h_le_452 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω).injective p
  have hunit : IsUnit (eval_nested_mv_polynomial c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_loc_14607, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨h_mem_1330, h_arg_703, h_arg_5916⟩ := hf f
  obtain ⟨h_arg_14794, h_arg_11939, h_arg_12291, h_mem_1241⟩ := h_arg_5916 AnalyticActionHypotheses h_le_452
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : WittCoordinateLift p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := eval_nested_mv_polynomial c' x' with hχ
  set ϑ := x (.inr none) with theta_pos_1
  have h_loc_9611 : cc.comp χ = eval_nested_mv_polynomial (cc ∘ c') (cc ∘ x') := comp_eval_nested cc c' x'
  have hc0 : graded_configuration_bound I (cc ∘ c') :=
    solution_map (cc.comp (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_loc_14607.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_loc_9611, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have h_loc_7325 : eval_nested_mv_polynomial (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_loc_9611]; exact hD0
    exact exists_unique_adic_variable_lift Ω (cc ∘ c') (cc ∘ x') a hc0 h_loc_7325 h.1 h.2
  obtain ⟨h_arg_11094, h_arg_14598, h_inj_61⟩ := polynomial_specialization_bound_holds p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have exists_weighted_homogeneous_monic_relation : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_arg_11094 (finCongr exists_weighted_homogeneous_monic_relation.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_arg_14598.trans (Fintype.prod_equiv (finCongr exists_weighted_homogeneous_monic_relation) _ _ fun i => rfl)
  have h_inj_150 : Function.Injective fun i => cc (Θ i) := h_inj_61.comp (finCongr exists_weighted_homogeneous_monic_relation.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h_ne_zero_73 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_loc_9611]
    have e1 : cc ∘ c' = algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evaluation_injective_of_omit_coordinate p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hlt_103 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_ne_zero_73 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_loc_16179, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hlt_103 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with h_arg_3884
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hlt_103 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_inj_108 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h_inj_150 (sub_right_inj.1 this)
  have hwt : ∀ i, (weighted_norm_mul_le ε i).coeff 0 ≠ 0 := witt_constant_coeff_ne_zero_1 p ε hε0 h_inj_108
  rw [hW] at h_arg_14794 h_arg_11939 h_arg_12291
  have h_loc_11412 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = AnalyticActionHypotheses (.inl j) := fun j =>
    (h_loc_16179 j j.2).trans (h_arg_14794 j).symm
  have hne_103 : (eval_nested_mv_polynomial c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, h_loc_23653, hR⟩ := fibre Ω x' hne_103
  set Isr_100 := h_loc_14607.unit with h_loc_17076
  set h_loc_16508 := h_mem_1330.unit with h_loc_23535
  have h_loc_7527 : (Isr_100 : WittVector p Ω) = χ 𝒜.D := h_loc_14607.unit_spec
  have h_loc_16023 : (h_loc_16508 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_mem_1330.unit_spec
  set satisfies_polynomial_system_1 : Fin 𝒜.W.natDegree → WittCoordinateLift p ζ Ω := fun i w => ↑Isr_100⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with h_arg_294
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑h_loc_16508⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (satisfies_polynomial_system_1 i) with h_arg_8169
  have scaled_root_bound : ∀ i, eval_polynomial_mv_polynomial c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [eval_polynomial_mv_polynomial, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_loc_5685 : ∀ i w, χ 𝒜.D * satisfies_polynomial_system_1 i w = eval_polynomial_mv_polynomial c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_loc_7527, h_arg_294]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have h_loc_5392 : ∀ i, χ 𝒜.D * (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = eval_polynomial_mv_polynomial c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← h_loc_7527, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Isr_100⁻¹ * ↑h_loc_16508 := by
    have := h_arg_703 β hβ
    rw [← h_loc_7527, ← h_loc_16023] at this
    rw [← this, Units.inv_mul_cancel_left]
  have h_ne_zero_1056 : cc β ≠ 0 := by rw [hβ']; exact ((Isr_100⁻¹ * h_loc_16508).isUnit.map cc).ne_zero
  have h_loc_19291 : ∀ i, cc (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', h_arg_8169, Option.elim]
      calc (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑h_loc_16508⁻¹ * ↑h_loc_16508) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (relation_term_map_some n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have h_mem_221 : R' ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_weight_filtration_add_2 (rename_lift_relation_mem_weight_filtration p _ h_loc_23653) (frobenius_pow_mem_weight_filtration p _ hn none)
  have exi_115 : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (satisfies_polynomial_system_1 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have h_integrable_31 : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (satisfies_polynomial_system_1 i) R := fun i => by
    have h3 := h_loc_5392 i
    have h2 := h_loc_5685 i
    have h1 := scaled_root_bound i
    exact hR (Θ i) _ (satisfies_polynomial_system_1 i) h1 h2 h3
  have hy : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [exi_115, h_integrable_31 i, h_loc_19291 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (satisfies_polynomial_system_1 i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (satisfies_polynomial_system_1 i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ h_ne_zero_1056), mul_one]
  have h_loc_15492 : ∀ i w, ε i ^ M * Z' i w = ∑ j, AnalyticActionHypotheses (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact clear_denominators_sum h_loc_16508 (ε i) _ _ _
        (parabolic_lie_automorphism_exp_of_nilpotent_ad M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_arg_12291
    | some w =>
      exact clear_denominators_sum Isr_100 (ε i) _ _ _
        (parabolic_lie_automorphism_exp_of_nilpotent_ad M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_arg_11939 w)
  have key := tr p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω AnalyticActionHypotheses ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_loc_11412 ⟨j, hj⟩⟩) h_loc_15492 h_mem_221 hy
  have hTU : cc (∑ i, weighted_norm_mul_le ε i ^ E) * cc (AnalyticActionHypotheses (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have h_loc_24996 : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => AnalyticActionHypotheses (.inl j) :=
      funext h_loc_11412
    rw [h_loc_24996, h_mem_1241, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := exists_bihomogeneous_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Base 𝒜.W.natDegree M ζ) Ω AnalyticActionHypotheses
  have hU : cc (AnalyticActionHypotheses (.inr (.inr ()))) ^ p ^ (n - 1) ∈ witt_evaluation_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n AnalyticActionHypotheses 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := pow_mem_witt_evaluation_1 exists_bihomogeneous_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n AnalyticActionHypotheses h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, prime_pow_mul_ratio_eq_one p hn] at this
  refine ⟨cc (AnalyticActionHypotheses (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, weighted_norm_mul_le ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (AnalyticActionHypotheses (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, weighted_norm_mul_le ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (AnalyticActionHypotheses (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, weighted_norm_mul_le ε i ^ E) ^ p ^ (n - 1) *
            (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, weighted_norm_mul_le ε i ^ E) * cc (AnalyticActionHypotheses (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ h_ne_zero_1056), mul_one]

theorem number_field_degree_condition_holds_1 : coefficient_condition_of_lift_and_degree := by
  intro tangent_finrank_eq_trdeg_of_adjoin_eq_top G G' hG trace N M n k hn
  obtain ⟨E, k', hb, com_108⟩ := polynomial_bound_of_trace_and_tangent G trace tangent_finrank_eq_trdeg_of_adjoin_eq_top N M n k hn
  refine ⟨E, k', hb.trans (hG.le (i := 3) ?_ (by norm_num)), com_108⟩
  set b := N + M + n + k
  have h1 : b + 1 ≤ G^[2] b := hG.1.up (i := 1) (by simpa using hG.1.weight_lt_of_boundary_bound b) (by norm_num)
  have h2 : G (b + 1) ≤ G^[2] b := by simpa using hG.1.apply_le_iterate_succ (i := 1) (by simpa using hG.1.weight_lt_of_boundary_bound b)
  have := hG.1.lev_100 h2 h1
  simpa [Nat.add_assoc] using this

end w_arith.V.EffectiveForm_1.FiniteIndexData
