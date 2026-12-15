module
public import P.DedekindExtensionCondition_M65650

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain MvPolynomial

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem local_height_sum_of_finite_support (h₀ : arithmetic_descent_condition) (h₁ : period_field_condition)
    (h₂ : period_specialization_condition) (h₃ : dedekind_ideal_hypothesis_3) (h₄ : local_height_change_by_place_order) (m : AffineFunctionFieldModel L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.local_height_contribution).Finite)
    (com_102 : ∀ w, m.local_height_contribution w ≠ ⊤ ∧ m.local_height_contribution w ≠ ⊥) (hreg : m.Regular_1) :
    (m.smul c hc).lang_silverman_constant = m.lang_silverman_constant := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((placeOrder_1 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.local_height_contribution w = ((m.local_height_contribution w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (com_102 w).1 (com_102 w).2).symm
  have hF' : ∀ w, (m.smul c hc).local_height_contribution w = (((m.local_height_contribution w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have h_loc_14234 : (Function.support fun w => (m.local_height_contribution w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have h_finite_136 : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have h_loc_12347 : (m.smul c hc).Regular_1 := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have h_finite_116 : (Function.support (m.smul c hc).local_height_contribution).Finite := by
    refine (h_loc_14234.union h_finite_136).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have h_ne_126 : ∀ w, (m.smul c hc).local_height_contribution w ≠ ⊤ ∧ (m.smul c hc).local_height_contribution w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).local_height_contribution w).toReal = (m.local_height_contribution w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have h_loc_1904 : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).archimedean_contribution s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.archimedean_contribution s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.archimedean_contribution s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ h_loc_12347 h_finite_116 h_ne_126, h₀ g L K m hreg hfin com_102, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib h_loc_14234 h_finite_136, hsa, Finset.sum_congr rfl fun s _ => h_loc_1904 s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end AffineFunctionFieldModel

theorem exists_compatible_period_evaluation_1 (h : number_field_integrality_condition_6) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
      period_evaluation_compatible L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold period_evaluation_compatible
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem lang_silverman_constant_eq_of_compatible (h₅ : base_change_volume_forms_eq) (h₆ : common_ring_extension_condition)
    (h₇ : archimedean_contribution_eq_of_ring_le) (h₈ : archimedean_contribution_eq_of_compatible) (m m' : AffineFunctionFieldModel L K g)
    (h_loc_19963 : m.compatible_model_relation m') : m.lang_silverman_constant = m'.lang_silverman_constant := by
  have hfin : ∀ w, m.local_height_contribution w = m'.local_height_contribution w := by
    intro w
    unfold AffineFunctionFieldModel.local_height_contribution AffineFunctionFieldModel.relative_place_values
    simp only [h₅ g L K m m' h_loc_19963]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', h_loc_16034⟩ := h₆ g L K m m'
  have hn : n.compatible_model_relation n' := by
    have e₁ : m.gram_form_eq_quadratic_of_sum = n.gram_form_eq_quadratic_of_sum := by simp only [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, hf, hx]
    have e₂ : m'.gram_form_eq_quadratic_of_sum = n'.gram_form_eq_quadratic_of_sum := by simp only [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, hf', hx']
    unfold AffineFunctionFieldModel.compatible_model_relation
    rw [← e₁, ← e₂]
    exact h_loc_19963
  have h_loc_1904 : ∀ s, m.archimedean_contribution s = m'.archimedean_contribution s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' h_loc_16034 hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold lang_silverman_constant AffineFunctionFieldModel.height_threshold_1
  simp only [hfin, h_loc_1904]

end AffineFunctionFieldModel

theorem polynomial_bound_of_dedekind_conditions (h₁ : dedekind_extension_condition_8) (h₂ : integrality_of_dedekind_extension_condition)
    (h₃ : arithmetic_lattice_condition_1) (h₄ : affine_model_condition_3)
    (h₅ : function_field_height_condition) : number_field_local_hypothesis_1 :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem embedded_theta_coordinate_condition (hP : number_field_integrality_condition_6) (hR : number_field_local_hypothesis_1) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
        embedded_coordinate_condition i (theta_value_at_level M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
          period_evaluation_compatible L i τ M F ρ ∧ ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := exists_compatible_period_evaluation_1 hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end AffineFunctionFieldModel

theorem dedekind_condition_of_height_one_bounds (h₁ : ideal_exponential_bound_condition) (h₂ : number_field_reduction_condition_1) :
    relative_prime_height_set_nonempty :=
  h₂ h₁

end w_arith.AbelianHeights_1
