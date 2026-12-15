module

public import P.IsAlgebraicOfMemAdjoin_M49428

@[expose] public section

noncomputable section
namespace Ari_102

namespace Con_101
variable {L : Type*} [Lattice L] [Con_101 L]

theorem val_le_val_1 {a b : L} (h : a ≤ b) : val a ≤ val b := Con_101.strict.monotone h

theorem distance_eq_val_sub_meet (a b : L) : is_term_conditional_prod a b = val a + val b - 2 * val (a ⊓ b) := by
  have := Con_101.sym_101 a b
  rw [is_term_conditional_prod]; linarith

theorem controlled_product_nonneg (a b : L) : 0 ≤ is_term_conditional_prod a b :=
  sub_nonneg.2 (val_le_val_1 (inf_le_left.trans le_sup_left))

theorem abs_val_sub_le_distance (a b : L) : |val a - val b| ≤ is_term_conditional_prod a b := by
  have h₁ := val_le_val_1 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := val_le_val_1 (inf_le_right : a ⊓ b ≤ b)
  rw [distance_eq_val_sub_meet, abs_le]
  constructor <;> linarith

theorem controlled_product_sup_inf_le (a b c : L) : is_term_conditional_prod (a ⊔ c) (b ⊔ c) + is_term_conditional_prod (a ⊓ c) (b ⊓ c) ≤ is_term_conditional_prod a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    val_le_val_1 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_le_val_1 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := Con_101.sym_101 (a ⊔ b) c
  have h₄ := Con_101.sym_101 (a ⊓ b) c
  rw [is_term_conditional_prod, is_term_conditional_prod, is_term_conditional_prod, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem indicator_product_subadditivity (a b a' b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') + is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have h₁ := controlled_product_sup_inf_le a b a'
  have h₂ := controlled_product_sup_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_inf_sub_le_distance (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ is_term_conditional_prod a b := by
  have h₁ := controlled_product_sup_inf_le a b u
  have h₂ := controlled_product_nonneg (a ⊔ u) (b ⊔ u)
  have h₃ := abs_val_sub_le_distance (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem meet_value_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := Con_101.sym_101 (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := val_le_val_1 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem inf_val_sub_le (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := abs_val_inf_sub_le_distance u a b
  rw [relative_value_eq_sub_of_le h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end Con_101

namespace CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (Con_101.eq_of_le_of_val_ge bot_le (h.trans_eq CompleteValuedLattice.val_bot.symm)).symm

theorem eq_top_of_maximal_value {a : L} (h : paired_integrals_eq_diagonal L ≤ val a) : a = ⊤ := Con_101.eq_of_le_of_val_ge le_top h

end CompleteValuedLattice
end Ari_102
