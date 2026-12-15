import P.DedekindLiftCondition_M53534

noncomputable section
namespace w_arith.HeightOneArithmetic
open NumberField Module w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness

private theorem exists_finite_support_partition {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

private theorem finite_support_neg_log_norm (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (x : Fin (q + 1) → F) (c : Place_1 F → Fin (q + 1)) :
    (fun w : Place_1 F => -Real.log (w.norm (x (c w)))).support.Finite := by
  refine (Set.finite_iUnion fun i : Fin (q + 1) =>
    (show {w : Place_1 F | x i ≠ 0 ∧ w.norm (x i) ≠ 1}.Finite from ?_)).subset ?_
  · by_cases hx : x i = 0
    · simp [hx]
    · exact ((hL F).2.2.1 (x i) hx).1.subset fun w hw => hw.2
  · intro w hw
    rw [Function.mem_support, neg_ne_zero, Real.log_ne_zero] at hw
    refine Set.mem_iUnion.2 ⟨c w, fun h0 => hw.1 ?_, hw.2.1⟩
    rw [h0]
    exact ((hL F).1 w 0 0).2.2.2.1.2 rfl

theorem bivariate_polynomial_condition_holds : field_approximation_error_of_effective_vojta := by
  intro hL e err hA g j k _ _ V q s 𝒜 K D A φ κ h a m σ hS hK hφ hκ hD hh h_loc_23078 hm hσ ha F _ _ _ P hP
  refine (hA g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ h_loc_23078 hm hσ ha F P hP).imp id fun H c S hc => ?_
  have hn : ∀ w : Place_1 F, 0 ≤ w.log_residue_norm := fun w => ((hL F).2.1 w 1 1).2.2.1
  have hfin := finite_support_neg_log_norm hL (fun i => P.value_1 (h i)) c
  obtain ⟨T₁, T, hT₁, hle⟩ := exists_finite_support_partition (n := fun w : Place_1 F => w.log_residue_norm) hfin hn
    (fun w => w ∈ S) (fun w => w ∉ S) fun w => Iff.rfl
  have hT := H c T (fun _ => D) (fun w => h (c w.1)) hc fun w => ⟨hD, hh _⟩
  simp only [Finset.sum_coe_sort T (fun w => -Real.log (w.norm (P.value_1 (h (c w)))) - w.log_residue_norm)] at hT
  have hS₁ : ∑ w ∈ T₁, w.log_residue_norm ≤ ∑ w ∈ S, w.log_residue_norm :=
    Finset.sum_le_sum_of_subset_of_nonneg hT₁ fun w _ _ => hn w
  linarith

end w_arith.HeightOneArithmetic
