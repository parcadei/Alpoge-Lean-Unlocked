module
public import P.DedekindExtensionCondition_M18511
public import P.PeriodRelationIdealPrime_M46425

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain MvPolynomial

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma local_height_contribution_eq (hF : base_change_volume_forms_eq) (m m' : AffineFunctionFieldModel L K g)
    (h_loc_19963 : m.compatible_model_relation m') : m.local_height_contribution = m'.local_height_contribution := by
  funext w
  unfold AffineFunctionFieldModel.local_height_contribution AffineFunctionFieldModel.relative_place_values
  simp only [hF g L K m m' h_loc_19963]

private lemma lang_silverman_constant_eq (hF : base_change_volume_forms_eq) (m m' : AffineFunctionFieldModel L K g)
    (h_loc_19963 : m.compatible_model_relation m') (h_loc_1904 : ∀ s, m.archimedean_contribution s = m'.archimedean_contribution s) :
    m.lang_silverman_constant = m'.lang_silverman_constant := by
  unfold lang_silverman_constant AffineFunctionFieldModel.height_threshold_1
  simp only [local_height_contribution_eq hF m m' h_loc_19963, h_loc_1904]

omit [NumberField L] in
private lemma regular_smul (hS : dedekind_ideal_hypothesis_3) (m : AffineFunctionFieldModel L K g) (c : L) (hc : c ≠ 0)
    (hm : m.Regular_1) : (m.smul c hc).Regular_1 := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have aev_102 : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using aev_102
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end AffineFunctionFieldModel

theorem dedekind_number_field_criterion_13 : uniform_arithmetic_condition_2 := by
  intro h_loc_22129 h_arg_10377 h_arg_7791 h_loc_23907 h_loc_2448 h_arg_10022 h_arg_12851 h_arg_10467 g
  obtain ⟨M₁, hM₁, hA⟩ := h_loc_22129 g
  obtain ⟨M₂, hM₂, hB⟩ := h_arg_10377 g
  obtain ⟨M₃, h_loc_4806, hC⟩ := h_arg_7791 g
  obtain ⟨M₄, h_loc_2953, hD⟩ := h_loc_2448 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_le_4040 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, parabolic_automorphism_of_scale⟩ := hA M hM d₁ τ hτ L i y hy hζ h_loc_20176 F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ h_loc_20176 F ρ hρ m' hm'
  have eva_108 := hC M hM d₃ τ hτ L i y hy hζ h_loc_20176 F ρ hρ m' hm'
  have com_102 : ∀ w, m'.local_height_contribution w ≠ ⊤ ∧ m'.local_height_contribution w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), eva_108 w⟩
  have hp : (m'.smul a ha).Regular_1 := AffineFunctionFieldModel.regular_smul h_arg_10467 m' a ha hm'
  have h_loc_19963 : m.compatible_model_relation (m'.smul a ha) := by
    change m.gram_form_eq_quadratic_of_sum = (m'.smul a ha).gram_form_eq_quadratic_of_sum
    rw [h_arg_10022, parabolic_automorphism_of_scale]
  have h_loc_1904 : ∀ s, m.archimedean_contribution s = (m'.smul a ha).archimedean_contribution s :=
    hD M hM h_le_4040 τ hτ L i y hy hζ h_loc_20176 F ρ hρ m (m'.smul a ha) hp h_loc_19963
  rw [AffineFunctionFieldModel.lang_silverman_constant_eq h_arg_12851 m (m'.smul a ha) h_loc_19963 h_loc_1904,
    AffineFunctionFieldModel.lang_silverman_constant_smul h_loc_23907 m' a ha hfin com_102 hm']

end w_arith.AbelianHeights_1
