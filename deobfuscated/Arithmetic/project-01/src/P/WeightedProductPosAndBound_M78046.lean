import Mathlib

set_option autoImplicit false
namespace estimate_le_of_index_le.FiniteCoding

def weighted_product_pos_and_bound (b : ℕ → ℕ) (k j : ℕ) : ℕ := if j % 2 = 0 then j else if j / 2 = 0 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1
theorem primrec_two_mul_add_one {α : Type} [Primcodable α] {g : α → ℕ} (h : Primrec g) : Primrec fun a => 2 * g a + 1 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h)
theorem primrec_unpair_fst : Primrec fun k : ℕ => k.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem primrec_unpair_snd : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrec_weighted_product {b : ℕ → ℕ} (hb : Primrec b) : Primrec₂ (weighted_product_pos_and_bound b) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) (primrec_two_mul_add_one (primrec_unpair_snd.comp Primrec.fst))
      (primrec_two_mul_add_one (hb.comp (primrec_unpair_fst.comp Primrec.fst))))
theorem primrec_const_five : Primrec₂ fun k _ : ℕ => 2 * k.unpair.2 + 1 := primrec_two_mul_add_one (primrec_unpair_snd.comp Primrec.fst)
theorem ext_derivation_quotient {T : Type} {c : T → ℕ} (h : Function.Injective c) (u : ℕ → ℂ) (z : ∀ n, (¬ ∃ i, c i = n) → u n = 0) : Function.extend c (u ∘ c) 0 = u := by
  funext n
  by_cases e : ∃ i, c i = n
  · obtain ⟨i, rfl⟩ := e
    exact h.extend_apply _ _ i
  · rw [Function.extend_apply' _ _ _ e, z n e]
    rfl
end estimate_le_of_index_le.FiniteCoding
