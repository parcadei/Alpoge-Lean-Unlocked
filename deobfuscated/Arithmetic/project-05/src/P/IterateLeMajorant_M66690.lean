module
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.is_intermediate_number_field
open w_arith.V.EffectiveForm_1

private theorem iterate_le_majorant {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_loc_21843, hj⟩ := blo_104
  obtain ⟨-, -, -, hmono, -, -, -, -, h_arg_9560, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G h_loc_21843
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump_1 G b' := h_arg_9560 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem growth_pair_le_of_iterate {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := blo_104.1
  have hG' := hJ'.1
  have ten_101 : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.lev_100 (hG.le_iterate_of_growth 2 g) (le_trans (by norm_num) (hG.thousand_le_majorant g))
    exact hG.pow_le_span_bounded_monomials (le_trans (by omega) a3) a3
  have h_mem_1959 : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (ten_101.trans (iterate_le_majorant blo_104 (by norm_num) le_rfl)))
  have h_measurable_43 : G m ≤ G^[30] m := hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := h_measurable_43
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := h_mem_1959
      _ ≤ G'' g := iterate_le_majorant hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.le_iterate_of_growth 30 m).trans (hm.trans h_mem_1959)).trans (hG'.iterate_le_size_add_mul le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.le_iterate_of_growth 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.lev_100 hm' hd
    calc G (m + d) ≤ G' (m + d) := iterate_le_majorant (c := 1) blo_104 (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := iterate_le_majorant hJ' (by norm_num) le_rfl

theorem add_self_pow_le_pow {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have int_109 : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [int_109]
  nlinarith

end Corollaries_1.LogCotangent_1.is_intermediate_number_field
