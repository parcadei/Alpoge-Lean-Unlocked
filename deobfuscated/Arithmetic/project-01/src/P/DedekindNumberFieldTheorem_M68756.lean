module
public import P.DedekindFieldCondition_M12422

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module

private lemma ereal_coe_sum_1 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma nat_mul_neg_add_le {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
    (h : y ≤ (n : EReal) * x) :
    (n : EReal) * -(x + (a : EReal)) ≤ -(y + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [EReal.coe_zero, zero_mul] at h ⊢
    simpa using EReal.neg_le_neg_iff.2 h
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, le_bot_iff] at h
    rw [h, EReal.bot_add, EReal.neg_bot]
    exact le_top
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn]
    exact bot_le
  | coe x =>
    induction y using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.neg_bot]; exact le_top
    | top =>
      rw [← EReal.coe_mul] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      nlinarith

variable {g : ℕ}

private lemma sum_archimedean_contribution {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : AffineFunctionFieldModel K E g) (hm : m.Regular_1) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archimedean_contribution s).toReal : ℝ) : EReal) := by
  rw [ereal_coe_sum_1]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma archimedean_contribution_comp_1 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AffineFunctionFieldModel K E g)
    (m' : AffineFunctionFieldModel L E' g) (hm : m.Regular_1)
    (h_loc_1904 : ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))) :
    m'.Regular_1 := fun s => by
  rw [h_loc_1904]
  exact hm _

private lemma regular_model_base_change {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : sum_restricted_embeddings_eq_finrank_mul_sum) (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g)
    (hm : m.Regular_1)
    (h_loc_1904 : ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L)))
    (hF : m'.height_threshold_1 ≤ ((finrank K L : ℝ) : EReal) * m.height_threshold_1) :
    ((finrank K L : ℝ) : EReal) * m.lang_silverman_constant ≤ m'.lang_silverman_constant := by
  have hm' := archimedean_contribution_comp_1 m m' hm h_loc_1904
  unfold AffineFunctionFieldModel.lang_silverman_constant
  rw [sum_archimedean_contribution m hm, sum_archimedean_contribution m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.archimedean_contribution s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archimedean_contribution s).toReal := by
    simp_rw [h_loc_1904]
    exact hsum K L fun t => 1 / 2 * Real.log (m.archimedean_contribution t).toReal
  rw [hA]
  exact nat_mul_neg_add_le (Nat.cast_nonneg _) _ hF

public theorem dedekind_number_field_theorem : dedekind_coordinate_condition_4 := by
  intro h_loc_3054 hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', h_loc_18213, hcoeff, h_loc_1904⟩ := h_loc_3054 g K L E E' φ hφ m
  have hm' := archimedean_contribution_comp_1 m m' hm h_loc_1904
  exact ⟨m', hm', regular_model_base_change hsum m m' hm h_loc_1904
    (hfin g K L E E' φ hφ hE m m' hm hm' h_loc_18213 hcoeff)⟩

end w_arith.AbelianHeights_1
