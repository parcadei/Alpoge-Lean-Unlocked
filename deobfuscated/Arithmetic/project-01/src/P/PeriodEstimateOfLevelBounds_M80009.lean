module

public import P.AuxiliarySizeBound_M39483
import P.ContinuousMatrixSpec_M50149
import P.DifferentialCoverTransform_M66420
import P.MeromorphicDifferentialEstimate_M15962
import P.PolynomialEvaluationMul_M85177
import P.ContinuousDifferentialTransfer_M11749
import P.GramFormNeZeroOfAlgebraicIndependent_M32231
import P.ValuationReductionInTower_M39280
import P.HeightOnePlaceBound_M22537
import P.IntermediateValuationExtension_M39941
import P.HenselianLocalRingOfEquiv_M97566
import P.ValuationExtensionConditionHolds_M88744
import P.ComapValuationLtOneIff_M10161
import P.ValuationMulLtOneOfLeOneOfLtOne_M73144
import P.ValuationIntermediateFieldTheorem_M55754
import P.ValuationTowerCompatibility_M74693
import P.ExistsValuationSubringComapEq_M54267
import P.HenselianComapFiniteExtension_M89622
import P.HenselianLocalRingOfEquiv_M65073
import P.ValuationSubringExtension_M19541
import P.DerivationMemAdjoin_M63894
import P.ValuationMapEqOneOfEqOne_M99904
import P.NumberFieldAlgebraProperty_M73477
import P.NumberFieldDedekindEstimate_M20751
import P.HeightConditionDedekind_M90527
import P.PolynomialEvaluationMul_M15815
import P.DifferentiableThetaValue_M16334
import P.ComplexMatrixIdentity_M04399
import P.FiniteSupportLogRationalPlaceNorm_M45425
import P.PeriodRelationIdealPrime_M90532
import P.FiniteNumberFieldFamilyTheorem_M02830
import P.DedekindNumberFieldTheorem_M68756
import P.StableUnderBaseChangedEndomorphism_M99292
import P.CardComplexEmbeddingsOverBase_M59853
import P.DedekindLocalConditionHolds_M02187
import P.HeightOnePrimeProperty_M95233
import P.ValuationExtensionOfLocalConditions_M46951
import P.FieldConditionOfIntegralHeightBounds_M25005

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module RealPolynomialCoordinates

private theorem period_estimate_of_level_bounds {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_le_2504 : dedekind_height_threshold g M b₀)
    (h_arg_9910 : uniform_degree_condition_1 g M hM) (h_loc_12608 : theta_degree_condition_2 g M hM δ)
    (h_loc_3615 : positive_level_condition_1 g M hM) :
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
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.local_height_contribution w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) := by
  have h_loc_11407 := continuous_matrix_spec
  have h_loc_17611 := number_field_polynomial_property_holds
  have h_loc_12277 := continuous_differential_transfer meromorphic_differential_estimate
    differential_polynomial_theorem
  have h_loc_8082 := measure_field_extension_theorem
  have hGE := number_field_integrality_condition_holds_3
  have h_loc_18171 := height_one_place_bound_3
  have h_loc_22363 := valuation_extension_of_local_conditions intermediate_valuation_extension
    valuation_extension_condition_verified valuation_extension_condition_holds_20
    valuation_extension_property_holds_4 intermediate_field_valuation_condition_holds_7
    valuation_intermediate_field_theorem valuation_tower_compatibility_1
    valuation_transfer_condition_holds valuation_extension_condition_valid
    valuation_center_property valuation_subring_extension arithmetic_trace_condition_holds
  have h_loc_5310 := number_field_ideal_estimate_holds
  have h_loc_4066 := number_field_algebra_property
  have h_loc_5137 := number_field_dedekind_estimate
  have h_loc_10555 := height_condition_dedekind
  have h_loc_7543 := number_field_polynomial_theorem_3
  have h_mem_2328 := analytic_polynomial_theorem
  have h_loc_2448 := complex_matrix_identity
  intro τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ hnorm m hm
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
    have hc : ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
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

theorem dedekind_number_field_condition_4 : dedekind_field_condition_68 := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM h_loc_24136 d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_loc_24136
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_loc_24136
  obtain ⟨hN₁, hb₀, h_loc_22160, h_le_2504, h_arg_9910, h_loc_12608, h_loc_3615⟩ := h₁ M hM hdvd
  have hloc := period_estimate_of_level_bounds hM hN₁ hb₀ h_le_2504 h_arg_9910 h_loc_12608 h_loc_3615
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ h_loc_20176 F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, szp_100⟩ := h_loc_22160 τ hτ K i y hy hζ h_loc_20176
  have hclosed : ∀ k : evaluation_field hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (evaluation_field hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy h_loc_20176 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_7006, h_loc_1959, hcomp⟩ :=
    dedekind_arithmetic_condition_holds_7 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_loc_20176 hclosed
  obtain ⟨m', hm', hle⟩ := integrality_of_field_conditions dedekind_number_field_theorem
    number_field_base_change_1 number_field_finite_family_1
    (field_condition_of_integral_height_bounds dedekind_local_condition_holds height_one_prime_property_1)
    g K K₁ (evaluation_field hM ρ) (evaluation_field hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : embedded_coordinate_condition i₁ (theta_value_at_level M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_loc_1904⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ h_loc_1959 F₁ ρ₁ h_le_7006 (szp_100 F₁ ρ₁ h_le_7006) m' hm'
  have key := lang_silverman_constant_le_log_height_bound g K₁ _ m' (Der_100 g M) _ a _ _ hy0 ha hN hb
    hfin h_loc_1904
  rw [finite_number_field_family_theorem K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_loc_3154 : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply ereal_le_of_pos_mul_le hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_loc_3154, auxiliary_size_bound_1]
  ring

end w_arith.AbelianHeights_1
