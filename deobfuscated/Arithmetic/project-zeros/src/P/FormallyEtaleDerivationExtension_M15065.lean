module

public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102

namespace Con_101
variable {L L' L'' : Type*} [Lattice L] [Con_101 L] [Lattice L'] [Con_101 L'] [Lattice L'']
  [Con_101 L'']

private theorem eq_of_controlled_product_le_all_pos {a b : L} (h : ∀ ε > 0, is_term_conditional_prod a b ≤ ε) : a = b :=
  letI := measure_metric (L := L); eq_of_forall_dist_le h

private theorem lattice_inf_bound (a b c d : L) : is_term_conditional_prod (a ⊓ b) (c ⊓ d) ≤ is_term_conditional_prod a c + is_term_conditional_prod b d := by
  linarith [indicator_product_subadditivity a c b d, controlled_product_nonneg_1 (a ⊔ b) (c ⊔ d)]

theorem controlled_product_with_indicator_map_le {f : L → L'} (hf : Monotone f)
    (wed_100 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b := by
  unfold is_term_conditional_prod
  linarith [val_mono (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    val_mono (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    wed_100 (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem lattice_lipschitz_estimate {s : Set L} (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 s) {f g : L → L'}
    (hf : ∀ a b, is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b)
    (hg : ∀ a b, is_term_conditional_prod (g a) (g b) ≤ is_term_conditional_prod a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_controlled_product_le_all_pos fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [symm_rel_triangle (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, controlled_product_with_indicator_comm b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ is_algebraic_of_mem_adjoin_1 {b | ∃ b', P b b'})
include val_eq inf

theorem controlled_product_congr {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    is_term_conditional_prod a' b' = is_term_conditional_prod a b := by
  rw [distance_eq_val_sub_meet, distance_eq_val_sub_meet, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem controlled_product_le (a : L) : ∃ c : L', ∀ x x', P x x' → is_term_conditional_prod c x' ≤ is_term_conditional_prod a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => is_term_conditional_prod a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => controlled_product_nonneg_1 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_ultralimit_functional y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [controlled_product_congr val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        symm_rel_triangle (y m) a (y n), controlled_product_with_indicator_comm (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (is_term_conditional_prod a x))
    fun n => by linarith [symm_rel_triangle c (y' n) x', controlled_product_with_indicator_comm c (y' n), symm_rel_triangle (y n) a x,
      controlled_product_congr    val_eq inf (hy n) hxx, controlled_product_with_indicator_comm (y n) a]

theorem formally_etale_derivation_extension : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using controlled_product_le val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact eq_of_rel_add_rel_eq_zero (le_antisymm (by simpa [controlled_product_self] using hf a a a' h) (controlled_product_nonneg_1 _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ abs_val_sub_le_controlled_product (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      abs_val_sub_le_controlled_product x a, hf a x x' hx, controlled_product_with_indicator_comm x a]
  · refine eq_of_controlled_product_le_all_pos fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), lattice_inf_bound a b x y, hf a x x' hx, hf b y y' hy,
      lattice_inf_bound (f a) (f b) x' y', symm_rel_triangle (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      controlled_product_with_indicator_comm (x' ⊓ y') (f a ⊓ f b)]
end Extend
end Con_101

end Ari_102
