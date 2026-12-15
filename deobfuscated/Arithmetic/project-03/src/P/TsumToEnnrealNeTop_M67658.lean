module
public import P.DedekindArithmeticOfHeightBound_M15766

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

private lemma ereal_coe_finset_sum_3 {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma tsum_to_ennreal_ne_top {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hfin : (Function.support f).Finite) : ∑' i, (f i).toENNReal ≠ ⊤ := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
    rw [hi, EReal.toENNReal_zero]]
  exact ENNReal.sum_ne_top.2 fun i _ => EReal.toENNReal_ne_top_iff.2 (htop i)

private lemma tsum_pos_sub_neg_eq_sum {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hbot : ∀ i, f i ≠ ⊥) (hfin : (Function.support f).Finite) :
    ∃ r : ℝ, ((∑' i, (f i).toENNReal : ENNReal) : EReal) -
      ((∑' i, (-f i).toENNReal : ENNReal) : EReal) = (r : EReal) := by
  have ha := tsum_to_ennreal_ne_top f htop hfin
  have hb := tsum_to_ennreal_ne_top (fun i => -f i)
    (fun i h => hbot i (EReal.neg_eq_top_iff.1 h)) (hfin.subset fun i hi h0 => hi (by simp [h0]))
  refine ⟨(∑' i, (f i).toENNReal).toReal - (∑' i, (-f i).toENNReal).toReal, ?_⟩
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal ha, EReal.coe_ennreal_toReal hb]

theorem number_field_real_estimate : real_constant_of_finite_local_height_support := by
  intro g L K _ _ _ _ m hreg hbot hc hfin
  obtain ⟨c, -, hcle⟩ := hc
  have htop : ∀ w, m.local_height_contribution w ≠ ⊤ := fun w =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hcle w)
  obtain ⟨a, ha⟩ := tsum_pos_sub_neg_eq_sum m.local_height_contribution htop hbot hfin
  have h_loc_1904 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) =
      ((1 / 2 * Real.log (m.archimedean_contribution s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  refine ⟨-(a + ∑ s : L →+* ℂ, 1 / 2 * Real.log (m.archimedean_contribution s).toReal), ?_⟩
  unfold AffineFunctionFieldModel.lang_silverman_constant AffineFunctionFieldModel.height_threshold_1
  rw [ha, Finset.sum_congr rfl fun s _ => h_loc_1904 s, ← ereal_coe_finset_sum_3, ← EReal.coe_add,
    ← EReal.coe_neg]

end w_arith.AbelianHeights_1
