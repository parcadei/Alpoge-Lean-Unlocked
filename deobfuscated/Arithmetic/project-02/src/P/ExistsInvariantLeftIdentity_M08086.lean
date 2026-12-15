import P.ExistsUniformTraceBound_M87425

noncomputable section

namespace w_arith.EffectiveForm_1

structure eval_translated_entry where
  val : ℝ

abbrev exi_112 (x : ℝ) : eval_translated_entry := ⟨x⟩

instance : Pol_100 eval_translated_entry := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace SublatticeShiftAndTailConditions
variable {α : Type} [Pol_100 α]

theorem bounded_sum_map_of_inv_bound {f : α → ℝ} (h : SublatticeShiftAndTailConditions f) (h' : SublatticeShiftAndTailConditions fun a => (f a)⁻¹) : SublatticeShiftAndTailConditions fun a => exi_112 (f a) := h.exi_114 h'

@[fun_prop] theorem bounded_sum_val {f : α → eval_translated_entry} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).val :=
  h.bounded_sum_of_size_le_1 fun _ => Nat.le_add_right _ _

theorem bounded_sum_inv {f : α → eval_translated_entry} (h : SublatticeShiftAndTailConditions f) : SublatticeShiftAndTailConditions fun a => (f a).val⁻¹ := h.bounded_sum_of_size_le_1 fun _ => Nat.le_add_left _ _

theorem bounded_sum_div {f : α → ℝ} {g : α → eval_translated_entry} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun a => f a / (g a).val :=
  hf.bounded_sum_absolute_value_mul hg.bounded_sum_inv

theorem bounded_sum_inv_1 (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : SublatticeShiftAndTailConditions fun a => (f a)⁻¹ := (const (1 : ℝ)).bounded_absolute_sum_of_le fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem bounded_sum_inv_nat_cast (f : α → ℕ) : SublatticeShiftAndTailConditions fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).bounded_absolute_sum_of_le fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem bounded_sum_weighted {f : α → eval_translated_entry} {g : α → ℝ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) (h : ∀ a, 1 ≤ g a) :
    SublatticeShiftAndTailConditions fun a => exi_112 ((f a).val / g a) :=
  bounded_sum_map_of_inv_bound (hf.bounded_sum_val.bounded_sum_absolute_value_mul (bounded_sum_inv_1 g h)) (by simpa using hg.bounded_sum_div hf)

theorem choose {β : Type} [Pol_100 β] {Q : α → β → Prop} {B : α → ℕ} (hB : SublatticeShiftAndTailConditions B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, SublatticeShiftAndTailConditions c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.bounded_sum_of_size_le_1 h1, h2⟩

end SublatticeShiftAndTailConditions

end w_arith.EffectiveForm_1
