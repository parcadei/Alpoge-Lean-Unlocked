module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module

private lemma ereal_coe_finset_sum_1 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_nat_mul_neg_add {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
    (n : EReal) * -(x + (a : EReal)) = -((n : EReal) * x + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hn]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn,
      EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.neg_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

variable {g : ℕ}

private lemma sum_archimedean_log_contributions {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : AffineFunctionFieldModel K E g) (hm : m.Regular_1) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archimedean_contribution s).toReal : ℝ) : EReal) := by
  rw [ereal_coe_finset_sum_1]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem finite_number_field_criterion : archimedean_place_condition := by
  intro h_loc_14065 h_loc_146 h_arg_3459 g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' h_loc_18213 hcoeff h_loc_1904
  have hfin : m'.height_threshold_1 = ((finrank K L : ℝ) : EReal) * m.height_threshold_1 :=
    h_loc_146 K L m.local_height_contribution m'.local_height_contribution fun w w' hw =>
      h_loc_14065 g K L E E' φ hφ hE m m' hm hm' h_loc_18213 hcoeff w w' hw
  have h_loc_14189 : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.archimedean_contribution s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.archimedean_contribution s).toReal := by
    simp_rw [h_loc_1904]
    exact h_arg_3459 K L fun t => 1 / 2 * Real.log (m.archimedean_contribution t).toReal
  unfold AffineFunctionFieldModel.lang_silverman_constant
  rw [sum_archimedean_log_contributions m hm, sum_archimedean_log_contributions m' hm', h_loc_14189, hfin,
    ereal_nat_mul_neg_add (Nat.cast_nonneg _)]

end w_arith.AbelianHeights_1
