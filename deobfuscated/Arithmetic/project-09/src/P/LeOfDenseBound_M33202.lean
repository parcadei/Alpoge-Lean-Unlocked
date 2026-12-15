module

public import P.FormallyEtaleDerivationExtension_M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102

namespace Con_101
variable {L L' : Type*} [Lattice L] [Con_101 L] [Lattice L'] [Con_101 L']

theorem rel_le_controlled_product_1 (a b : L) : rel a b ≤ is_term_conditional_prod a b := by linarith [derivation_correction_formula a b, rel_nonneg b a]

theorem rel_le_rel_add_controlled_products (a b a' b' : L) : rel a b ≤ rel a' b' + is_term_conditional_prod a a' + is_term_conditional_prod b b' := by
  linarith [rel_triangle_1 a a' b, rel_triangle_1 a' b' b, rel_le_controlled_product_1 a a', rel_le_controlled_product_1 b' b, controlled_product_with_indicator_comm b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'})
include short

theorem controlled_product_antitone {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : is_term_conditional_prod a' b' ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem controlled_product_le_of_related (a : L) : ∃ c : L', ∀ x x', P x x' → is_term_conditional_prod c x' ≤ is_term_conditional_prod a x := by
  choose b hb mab_100 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_ultralimit_functional b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [controlled_product_antitone short (hb' m) (hb' n), symm_rel_triangle (b m) a (b n), controlled_product_with_indicator_comm (b m) a, mab_100 m, mab_100 n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (is_term_conditional_prod a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [controlled_product_antitone short (hb' n) hx, symm_rel_triangle c (b' n) x', controlled_product_with_indicator_comm c (b' n), symm_rel_triangle (b n) a x,
    controlled_product_with_indicator_comm (b n) a, mab_100 n]

theorem exists_order_hom_preserving_value (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using controlled_product_le_of_related short dense
  refine ⟨⟨f, fun a b hab => le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    eq_of_rel_add_rel_eq_zero (le_antisymm ((hf a a a' h).trans_eq (controlled_product_self a)) (controlled_product_nonneg_1 _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, mab_100⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, valuation_aeval_lt_one_iff_specialize⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_le_rel_add_controlled_products (f a) (f b) x' y', short hx hy, rel_le_rel_add_controlled_products x y a b, ree_100 hab, hf a x x' hx,
      hf b y y' hy, controlled_product_with_indicator_comm x a, controlled_product_with_indicator_comm y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, mab_100⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le_controlled_product (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le_controlled_product a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem le_of_dense_bound {s : Set L} (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, is_term_conditional_prod a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, mab_100⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [mab_100 b hab, h b hb]

end Con_101

namespace CompleteValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem map_eq_sup_of_disjoint {f : L → L'} (hf : Monotone f) (wed_100 : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (Con_101.eq_of_le_of_val_ge (sup_le (hf ha) (hf hb)) ?_).symm
  have := Con_101.sym_101 (f a) (f b)
  rw [ind.eq_bot, val_bot, wed_100, wed_100] at this
  rw [wed_100]
  linarith

end CompleteValuedLattice

end Ari_102
