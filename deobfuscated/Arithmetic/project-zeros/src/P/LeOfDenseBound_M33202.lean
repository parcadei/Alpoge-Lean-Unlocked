module

public import P.FormallyEtaleDerivationExtension_M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102

namespace Con_101
variable {L L' : Type*} [Lattice L] [Con_101 L] [Lattice L'] [Con_101 L']

theorem rel_le_controlled_product_1 (a b : L) : rel a b ≤ is_term_conditional_prod a b := by
  linarith [derivation_correction_formula a b, rel_nonneg b a]

theorem rel_le_rel_add_controlled_products (a b a' b' : L) : rel a b ≤ rel a' b' + is_term_conditional_prod a a' + is_term_conditional_prod b b' := by
  linarith [rel_triangle_1 a a' b, rel_triangle_1 a' b' b, rel_le_controlled_product_1 a a', rel_le_controlled_product_1 b' b,
    controlled_product_with_indicator_comm b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'})
include short

theorem controlled_product_antitone {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : is_term_conditional_prod a' b' ≤ is_term_conditional_prod a b := by
  linarith [derivation_correction_formula a b, derivation_correction_formula a' b', short ha hb, short hb ha]

include dense

theorem controlled_product_le_of_related (a : L) : ∃ c : L', ∀ x x', P x x' → is_term_conditional_prod c x' ≤ is_term_conditional_prod a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have analytic_polynomial_condition_of_special_linear : Tendsto (fun n => is_term_conditional_prod a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => controlled_product_nonneg_1 _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_ultralimit_functional b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [controlled_product_antitone short (hP m) (hP n), symm_rel_triangle (b m) a (b n), controlled_product_with_indicator_comm (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add analytic_polynomial_condition_of_special_linear).add_const (is_term_conditional_prod a x)) fun n => ?_⟩
  linarith [symm_rel_triangle c (b' n) x', controlled_product_with_indicator_comm c (b' n), controlled_product_antitone short (hP n) hx,
    symm_rel_triangle (b n) a x, controlled_product_with_indicator_comm (b n) a]

theorem exists_order_hom_preserving_value (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using controlled_product_le_of_related short dense
  have mab_100 : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ is_term_conditional_prod a x < ε ∧ is_term_conditional_prod (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := mab_100 a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := mab_100 b (by positivity : 0 < ε / 4)
    linarith [rel_le_rel_add_controlled_products (g a) (g b) x' y', short hx hy, rel_le_rel_add_controlled_products x y a b, controlled_product_with_indicator_comm x a,
      controlled_product_with_indicator_comm y b]
  have com_102 : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := mab_100 a (by positivity : 0 < ε / 2)
      have e := abs_val_sub_le_controlled_product (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        abs_val_sub_le_controlled_product a x]
  exact ⟨⟨g, fun a b h => le_of_rel_nonpos ((hrel a b).trans (ree_100 h).le)⟩, fun a a' ha =>
    eq_of_rel_add_rel_eq_zero (le_antisymm ((hg a a a' ha).trans (controlled_product_self a).le) (controlled_product_nonneg_1 _ _)), com_102⟩
end Extend

theorem le_of_dense_bound {s : Set L} (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, is_term_conditional_prod a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, period_pairing_add_left_1⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [period_pairing_add_left_1 b hab, h b hb]

end Con_101

namespace CompleteValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem map_eq_sup_of_disjoint {f : L → L'} (hf : Monotone f) (wed_100 : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (Con_101.eq_of_le_of_val_ge (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := Con_101.sym_101 (f a) (f b)
  rw [disjoint_iff.mp ind, CompleteValuedLattice.val_bot] at hm
  linarith [wed_100 a, wed_100 b, wed_100 x]

end CompleteValuedLattice

end Ari_102
