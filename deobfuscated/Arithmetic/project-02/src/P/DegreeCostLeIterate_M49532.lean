module
public import P.Jump_M35996

@[expose] public section

namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_growth_condition
open w_arith.V.EffectiveForm_1

def iterated_degree_bound (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem degree_cost_le_iterate {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * iterated_degree_bound (n * m) c g ≤ G' (g + n) := by
  have hG := blo_104.1
  have hL : Lift G G' := theta_locus_at.lift (i := 0) blo_104
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have ten_101 : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.iterate_le_size_add_mul (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.le_iterate_of_growth 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.le_iterate_of_growth 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.add_two_le_majorant_1 b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans ten_101
  have hN : n * m ≤ G^[2] b := hG.mat_101 hn1 hm1
  have par_101 : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.pow_le_span_bounded_monomials ten_101 h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.mat_101 par_101 (hG.up hg1 (by norm_num)))
  have hlo_110 : c + 1 ≤ G^[4] b := hG.lev_100 hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.pow_le_span_bounded_monomials hlo_110 (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.lev_100 hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.two_pow_succ_le_of_scale_separation hg2
  have h_loc_13110 : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.mat_101 (hG.up hg2 (by norm_num)) hcg
  have h_le_1064 : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.mat_101 h_loc_13110 (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.pow_le_span_bounded_monomials hN (hG.up h2 (by norm_num))
  have h_loc_7281 : 2 ^ (n * m) ≤ G^[3] b := hG.two_pow_succ_le_of_scale_separation hN
  have matrix_differential_eq : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.mat_101 hN2 h_loc_7281
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.pow_le_span_bounded_monomials h_le_1064 (hG.up hN (by norm_num))
  have h_le_1346 : iterated_degree_bound (n * m) c g ≤ G^[9] b := hG.mat_101 (hG.up matrix_differential_eq (by norm_num)) hBN
  have hT : n * m * iterated_degree_bound (n * m) c g ≤ G^[10] b := hG.mat_101 (hG.up hN (by norm_num)) h_le_1346
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_growth_condition
