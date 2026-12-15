module

public import P.IsAlgebraicOfMemAdjoin_M49428

@[expose] public section

noncomputable section
namespace Ari_102

namespace Con_101
variable {L : Type*} [Lattice L] [Con_101 L]

theorem val_le_val_1 {a b : L} (h : a ≤ b) : val a ≤ val b := val_mono h

theorem distance_eq_val_sub_meet (a b : L) : is_term_conditional_prod a b = val a + val b - 2 * val (a ⊓ b) := by
  have := sym_101 a b
  unfold is_term_conditional_prod
  linarith

theorem controlled_product_nonneg (a b : L) : 0 ≤ is_term_conditional_prod a b := controlled_product_nonneg_1 a b

theorem abs_val_sub_le_distance (a b : L) : |val a - val b| ≤ is_term_conditional_prod a b := abs_val_sub_le_controlled_product a b

theorem controlled_product_sup_inf_le (a b c : L) : is_term_conditional_prod (a ⊔ c) (b ⊔ c) + is_term_conditional_prod (a ⊓ c) (b ⊓ c) ≤ is_term_conditional_prod a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := sym_101 (a ⊔ b) c
  have dot_product_singleton_words := sym_101 (a ⊓ b) c
  have l1 := val_mono (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have exists_square_decomposition_of_quartic := val_mono (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold is_term_conditional_prod
  rw [e1, e2]
  linarith

theorem indicator_product_subadditivity (a b a' b' : L) :
    is_term_conditional_prod (a ⊔ a') (b ⊔ b') + is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ is_term_conditional_prod a b + is_term_conditional_prod a' b' := by
  have h1 := controlled_product_sup_inf_le a b a'
  have h2 := controlled_product_sup_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_inf_sub_le_distance (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ is_term_conditional_prod a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (abs_val_sub_le_controlled_product _ _).trans (controlled_product_inf_le_1 a b u)

theorem meet_value_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := sym_101 (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := val_mono (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem inf_val_sub_le (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := sym_101 (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := val_mono (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end Con_101

namespace CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ := eq_bot_of_val_nonpos_1 h

theorem eq_top_of_maximal_value {a : L} (h : paired_integrals_eq_diagonal L ≤ val a) : a = ⊤ := eq_top_of_le_val h

end CompleteValuedLattice
end Ari_102
