module

public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102

namespace Con_101
variable {L L' L'' : Type*} [Lattice L] [Con_101 L] [Lattice L'] [Con_101 L'] [Lattice L''] [Con_101 L'']

theorem controlled_product_with_indicator_map_le {f : L → L'} (hf : Monotone f)
    (wed_100 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b :=
  (sub_le_sub (val_mono (hf.le_map_sup a b)) (val_mono (hf.map_inf_le a b))).trans (wed_100 _ _ inf_le_sup)

theorem lattice_lipschitz_estimate {s : Set L} (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 s) {f g : L → L'} (hf : ∀ a b, is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b)
    (hg : ∀ a b, is_term_conditional_prod (g a) (g b) ≤ is_term_conditional_prod a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (controlled_product_nonneg_1 _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := symm_rel_triangle (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, controlled_product_with_indicator_comm] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'})
include val_eq inf

theorem controlled_product_congr {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : is_term_conditional_prod a' b' = is_term_conditional_prod a b := by
  rw [distance_eq_val_sub_meet, distance_eq_val_sub_meet, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem controlled_product_le (a : L) : ∃ c : L', ∀ x x', P x x' → is_term_conditional_prod c x' ≤ is_term_conditional_prod a x := by
  choose b hb mab_100 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_ultralimit_functional b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [controlled_product_congr val_eq inf (hb' m) (hb' n)]
    linarith [symm_rel_triangle (b m) a (b n), controlled_product_with_indicator_comm (b m) a, mab_100 m, mab_100 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (is_term_conditional_prod a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := controlled_product_congr val_eq inf (hb' n) hx
  linarith [symm_rel_triangle c (b' n) x', controlled_product_with_indicator_comm c (b' n), symm_rel_triangle (b n) a x, controlled_product_with_indicator_comm (b n) a, mab_100 n]

theorem formally_etale_derivation_extension : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using controlled_product_le val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_rel_add_rel_eq_zero (le_antisymm ((hf a a a' h).trans_eq (controlled_product_self a)) (controlled_product_nonneg_1 _ _))
  have exists_eval_growth_lipschitz : ∀ a b, is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, mab_100⟩ := dense b (ε / 2) (half_pos hε)
    linarith [symm_rel_triangle (f a) x' (f b), controlled_product_with_indicator_comm x' (f b), hf a x x' hx, hf b x x' hx, symm_rel_triangle a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, mab_100⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le_controlled_product (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le_controlled_product a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine lattice_lipschitz_estimate dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (exists_eval_growth_lipschitz _ _).trans (controlled_product_inf_le_1 ..)) (fun _ _ => (controlled_product_inf_le_1 ..).trans (exists_eval_growth_lipschitz _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine lattice_lipschitz_estimate dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (exists_eval_growth_lipschitz _ _).trans (controlled_product_inf_le_1 ..)) (fun _ _ => (controlled_product_inf_le_1 ..).trans (exists_eval_growth_lipschitz _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end Con_101

end Ari_102
