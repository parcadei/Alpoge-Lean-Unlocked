import P.LogarithmicBoundOfIdealCondition_M89471

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_neg_3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem house_sub_le_2 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← house_neg_3 z]
  exact house_add_le x (-z)

private theorem integral_family_id_zero : integral_family_condition (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem integral_family_add {x z : F} (hx : integral_family_condition (id : 𝓞 F → 𝓞 F) x)
    (hz : integral_family_condition (id : 𝓞 F → 𝓞 F) z) : integral_family_condition (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem integral_family_sub_1 {x z : F} (hx : integral_family_condition (id : 𝓞 F → 𝓞 F) x)
    (hz : integral_family_condition (id : 𝓞 F → 𝓞 F) z) : integral_family_condition (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem integral_family_integer_mul {x : F} (hx : integral_family_condition (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    integral_family_condition (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def denominator_ideal_3 (y : F) : Ideal (𝓞 F) where
  carrier := {t | integral_family_condition (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact integral_family_add ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact integral_family_id_zero
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact integral_family_integer_mul ht c

theorem number_field_ideal_condition_holds_2 : integral_family_of_ideal_norm := by
  intro hei_109 F _ _ g R ε hR hε h_le_3574
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ h_loc_230, integral_family_condition (id : 𝓞 F → 𝓞 F) h_loc_230 ∧ house ((s₀ : F) * g - h_loc_230) ≤ ε
  · obtain ⟨s₀, hs₀, h_arg_1137, h_loc_230, parameter_pos_1, h_arg_12054⟩ := hex
    have h_loc_22595 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨h_loc_230 / s₀, denominator_ideal_3 (h_loc_230 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ denominator_ideal_3 (h_loc_230 / (s₀ : F)) := by
        change integral_family_condition (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (h_loc_230 / s₀))
        rwa [mul_div_cancel₀ _ h_loc_22595]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s h_lt_54 ⟨η, hη, h_le_4691⟩
      have hlo_102 : (s : F) * h_loc_230 = (s₀ : F) * η := by
        by_contra eva_108
        have hd : integral_family_condition (id : 𝓞 F → 𝓞 F) ((s : F) * h_loc_230 - (s₀ : F) * η) :=
          integral_family_sub_1 (integral_family_integer_mul parameter_pos_1 s) (integral_family_integer_mul hη s₀)
        have hrw : (s : F) * h_loc_230 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - h_loc_230) := by ring
        have h_loc_18716 : house ((s : F) * h_loc_230 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - h_loc_230)) := house_sub_le_2 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - h_loc_230) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul h_arg_1137 h_le_4691 (house_nonneg _) hR)
                  (mul_le_mul h_lt_54 h_arg_12054 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have h_loc_15676 := hei_109 F _ hd (sub_ne_zero.mpr eva_108)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (h_loc_230 / s₀) = η := by
        rw [mul_div_assoc', hlo_102, mul_div_cancel_left₀ _ h_loc_22595]
      refine ⟨?_, ?_⟩
      · change integral_family_condition (id : 𝓞 F → 𝓞 F) ((s : F) * (h_loc_230 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact h_le_4691
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact integral_family_id_zero
    · rintro s h_lt_54 ⟨η, hη, h_le_4691⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, h_lt_54, η, hη, h_le_4691⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end w_arith.AllDegreesForm_1
