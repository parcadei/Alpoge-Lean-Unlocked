module
public import P.NumberFieldValuationHypothesis_M79652

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
open TopologicalSpace ProperIntegralVariety

theorem finsum_eq_sum_on_finset {α : Type*} {l : α → ℝ} (hl : l.support.Finite)
    (p : α → Prop) :
    ∃ T : Finset α, (∀ w ∈ T, p w) ∧ ∑ᶠ (w : α) (_ : p w), l w = ∑ w ∈ T, l w := by
  classical
  refine ⟨hl.toFinset.filter p, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hl.toFinset.filter p)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [finsum_eq_if, (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Function.mem_support, finsum_eq_if] at hw
    split_ifs at hw with hp
    · simp [hp, hw]
    · exact absurd rfl hw

theorem log_residue_norm_nonneg {F : Type} [Field F] [NumberField F] (w : Place_1 F) : 0 ≤ w.log_residue_norm := by
  cases w with
  | inl v => simp [Place_1.log_residue_norm]
  | inr v => exact Real.log_natCast_nonneg _

theorem exists_proper_closed_superset (hU : local_number_field_condition) {k : Type} [Field k] {V : ProperIntegralVariety k}
    (D : V.CartierDivisor) (Z : Closeds V.X) (int_109 : Z ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ Z ≤ Z' ∧ D.log_has_finite_support_of_finite_ne_one ⊆ Z' := by
  obtain ⟨-, hsupp, hunion⟩ := hU k V
  obtain ⟨Z₁, h_loc_16244, hs⟩ := hsupp D
  obtain ⟨Z', hZ', hle⟩ :=
    hunion Bool (fun b => if b then Z else Z₁) (by intro b; cases b <;> simpa)
  exact ⟨Z', hZ', by simpa using hle true,
    hs.trans (by simpa using SetLike.coe_subset_coe.2 (hle false))⟩

end w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
