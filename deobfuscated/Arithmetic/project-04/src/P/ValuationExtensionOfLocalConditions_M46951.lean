module
public import P.PeriodNeighborhood_M54826
public import P.IntermediateValuationConditionHolds_M50325
public import P.ValuationLtOneOfInvNotMem_M18382
public import P.FinitePlaceValuationNatCastLeOne_M60256
public import P.ValuationPowSubEqDiv_M04014
public import P.DerivationEvalOfSingleCoordinate_M74831
public import P.AffineChartToSections_M13684
public import P.DedekindFieldCondition_M12422
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem arithmetic_field_reduction (hIn : dedekind_field_condition_9) (h_loc_11407 : exists_ne_zero_theta_value)
    (h_loc_17611 : dedekind_prime_condition_42) (h_loc_12277 : dedekind_specialization_hypothesis)
    (h_loc_8082 : dedekind_constraint_of_prime_and_specialization) (hGE : number_field_integrality_condition_3) (h_loc_18171 : number_field_integral_extension_condition)
    (h_loc_22363 : number_field_ideal_condition) (h_loc_5310 : relative_place_values_lower_bound) (h_loc_4066 : base_change_volume_forms_proportional)
    (h_loc_5137 : relative_place_bound_of_ideal_estimates) (h_loc_10555 : le_local_height_of_le_relative_values) (h_loc_7543 : height_one_factorization_condition)
    (h_mem_2328 : twisted_period_eval_on_scalars) (h_loc_2448 : archimedean_log_bound_of_det_bound) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      uniform_level_condition g M hM N₁ ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
        embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        period_relation_ideal_base_change L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
          period_evaluation_compatible L i τ M F ρ → integral_specialization_condition_1 hM ρ y N₁ →
          ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.local_height_contribution w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, h_loc_22160, h_le_2504, h_arg_9910, h_loc_12608, h_loc_3615⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), h_loc_22160,
    fun τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ hnorm m hm => ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
    have h0 : ∀ c, theta_value_at_level M τ c = 0 := fun c => by
      have := congrFun h_ne_zero_697 c
      simpa using this
    have h := h_le_2504 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have h_loc_24386 : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
    intro h0
    have hmem : X (standard_derivation_conditions hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = period_relation_ideal L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := h_loc_11407 g M τ hτ (standard_derivation_conditions hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have h_loc_7502 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
      {ε : Der_100 g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ h_loc_8506
    have h0 : ∀ c, theta_value_at_level M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [h_loc_8506, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := h_le_2504 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have h_loc_24267 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, exists_det_difference_representation, hκ, h_loc_23040⟩ := hs i
  obtain ⟨a, ha, complex_function_pairing⟩ := h_loc_8082 h_loc_17611 h_loc_12277 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε exists_det_difference_representation
    (h_loc_3615 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε exists_det_difference_representation)
    (h_arg_9910 τ hτ L i y hy hζ h_loc_20176 F ρ hρ i τ' σ ε hτ' hε exists_det_difference_representation)
    (mul_ne_zero (pow_ne_zero _ (h_loc_7502 hτ' hε hκ)) (pow_ne_zero _ h_loc_24267)) h_loc_23040 hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := h_loc_5137 hGE h_loc_18171 h_loc_22363 h_loc_5310 h_loc_4066 g M hM L y F ρ m m₀ a N₁ δ h_loc_24386 hy0 ha hN₁ hBI
      (h_loc_12608 τ hτ L i y hy F ρ hρ) complex_function_pairing w
    apply h_loc_10555 g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj h_loc_11385
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj h_loc_11385
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, exists_det_difference_representation, hκ, h_loc_23040⟩ := hs s
    have h1 := h_loc_17611 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε exists_det_difference_representation complex_function_pairing
    have h2 := h_mem_2328 g M L F ρ s τ' σ ε hτ' hε exists_det_difference_representation a
    have hc : ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, h_loc_23040] with z e1 e2 spe_100
      rw [e1, spe_100]
      change twisted_period_evaluation s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := h_loc_7543 g M hM L F ρ s τ' σ ε m _ hτ' hε exists_det_difference_representation
      (h_loc_3615 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε exists_det_difference_representation) hc
    have hr := h_loc_2448 g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (h_le_2504 τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem valuation_extension_of_local_conditions (h_arg_3787 : henselian_dvr_with_integral_log_deriv)
    (h_arg_2601 : valuation_extension_condition_48) (h_arg_6851 : valuation_extension_condition_79)
    (h_arg_11918 : incompatible_small_root_and_shift) (h_arg_1138 : intermediate_field_valuation_condition_59)
    (h_arg_6221 : valuation_integrality_condition_5) (h_arg_10008 : valuation_restriction_condition_9)
    (h_arg_8144 : valuation_transfer_condition) (h_arg_1531 : valuation_mem_iff_norm_mem_reduction)
    (h_arg_14825 : valuation_field_compatibility) (h_arg_5592 : intermediate_valuation_condition_6)
    (h_loc_22363 : arithmetic_trace_condition) : number_field_ideal_condition :=
  have hU : valuation_unique_of_henselian_comap := h_arg_1138 h_arg_11918
  h_loc_22363 (intermediate_valuation_condition_holds_5 (h_arg_6851 (h_arg_2601 h_arg_3787))
    (h_arg_8144 (valuation_condition_of_extension h_arg_6221 (h_arg_10008 hU)))
    (intermediate_valuation_estimate_2 (h_arg_1531 hU)
      (valuation_derivation_condition_holds (h_arg_14825 hU h_arg_6221 (h_arg_10008 hU)))) (valuation_extension_relation (valuation_independence_of_intermediate_valuation h_arg_5592 hU)))

theorem height_one_local_comparison (hIn : dedekind_field_condition_9) (h_loc_11407 : exists_ne_zero_theta_value)
    (h_loc_17611 : dedekind_prime_condition_42) (analytic_differentiability_3 : period_neighborhood_integrality_condition)
    (h_arg_14298 : periodic_quotient_locally_square_integrable) (h_loc_12277 : period_neighborhood_dedekind_hypothesis)
    (h_loc_8082 : dedekind_constraint_of_prime_and_specialization) (hGE : number_field_integrality_condition_3) (h_loc_18171 : number_field_integral_extension_condition)
    (h_le_8086 : number_field_ideal_condition) (h_loc_5310 : relative_place_values_lower_bound)
    (h_loc_4066 : base_change_volume_forms_proportional) (h_loc_5137 : relative_place_bound_of_ideal_estimates) (h_loc_10555 : le_local_height_of_le_relative_values)
    (h_loc_7543 : height_one_factorization_condition) (h_mem_2328 : twisted_period_eval_on_scalars) (h_loc_2448 : archimedean_log_bound_of_det_bound) :
    local_height_contribution_lower_bounds := by
  intro g
  obtain ⟨M₀, h_loc_3537, h⟩ := arithmetic_field_reduction hIn h_loc_11407 h_loc_17611 (h_loc_12277 analytic_differentiability_3 h_arg_14298) h_loc_8082 hGE h_loc_18171
    h_le_8086 h_loc_5310 h_loc_4066 h_loc_5137 h_loc_10555 h_loc_7543 h_mem_2328 h_loc_2448 g
  refine ⟨M₀, h_loc_3537, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, h_loc_1904⟩ := hloc τ hτ L i y hy hζ h_loc_20176 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, h_loc_1904⟩

theorem ereal_le_of_pos_mul_le {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem height_one_comparison (hIn : dedekind_field_condition_9) (h_loc_11407 : exists_ne_zero_theta_value)
    (h_loc_17611 : dedekind_prime_condition_42) (analytic_differentiability_3 : period_neighborhood_integrality_condition)
    (h_arg_14298 : periodic_quotient_locally_square_integrable) (h_loc_12277 : period_neighborhood_dedekind_hypothesis)
    (h_loc_8082 : dedekind_constraint_of_prime_and_specialization) (hGE : number_field_integrality_condition_3) (h_loc_18171 : number_field_integral_extension_condition)
    (h_le_8086 : number_field_ideal_condition) (h_loc_5310 : relative_place_values_lower_bound)
    (h_loc_4066 : base_change_volume_forms_proportional) (h_loc_5137 : relative_place_bound_of_ideal_estimates) (h_loc_10555 : le_local_height_of_le_relative_values)
    (h_loc_7543 : height_one_factorization_condition) (h_mem_2328 : twisted_period_eval_on_scalars) (h_loc_2448 : archimedean_log_bound_of_det_bound)
    (h_loc_2605 : dedekind_field_condition_2) (h_loc_18719 : period_compatible_compositum_condition) (h_le_1965 : dedekind_integrality_condition_23)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), uniform_model_condition g M hM)
    (hBC : lang_silverman_constant_base_change_le) : level_log_height_bound := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := arithmetic_field_reduction hIn h_loc_11407 h_loc_17611 (h_loc_12277 analytic_differentiability_3 h_arg_14298) h_loc_8082 hGE h_loc_18171
    h_le_8086 h_loc_5310 h_loc_4066 h_loc_5137 h_loc_10555 h_loc_7543 h_mem_2328 h_loc_2448 g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, h_loc_22160, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_loc_20176 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, szp_100⟩ := h_loc_22160 τ hτ L i y hy hζ h_loc_20176
  have hclosed : ∀ k : evaluation_field hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (evaluation_field hM ρ)) :=
    hAlg g M hM τ hτ L i y hy h_loc_20176 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_7006, h_loc_1959, hcomp⟩ := h_loc_18719 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_loc_20176 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (evaluation_field hM ρ) (evaluation_field hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : embedded_coordinate_condition i₁ (theta_value_at_level M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_loc_1904⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_loc_1959 F₁ ρ₁ h_le_7006 (szp_100 F₁ ρ₁ h_le_7006) m' hm'
  have key := h_loc_2605 g L₁ _ m' (Der_100 g M) _ a N b hy0 ha hN hb hfin h_loc_1904
  rw [h_le_1965 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_loc_3154 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply ereal_le_of_pos_mul_le hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_loc_3154]
  ring

end w_arith.AbelianHeights_1
