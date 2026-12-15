module
public import P.Jump_M35996

@[expose] public section

namespace Corollaries_1.LogCotangent_1.has_finite_place
open w_arith.V.EffectiveForm_1

theorem theta_locus_growth_bounds {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, h_arg_3746, h_loc_102, -, -, h_loc_9611, -⟩ := polynomial_presentation_property G blo_104.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (h_loc_102 g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (h_arg_3746 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (h_arg_3746 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have abv_100 := h_arg_3746 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have h_ne_zero_575 := h_arg_3746 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := h_arg_3746 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) h_ne_zero_575.2.1
  have h_loc_9582 := h_arg_3746 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have h_loc_20732 := h_arg_3746 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up abv_100.2.1 (by norm_num)) h_loc_9582.2.1
  have hlo_156 := (h_arg_3746 9 g _ _ h_loc_20732.1 h_loc_20732.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (h_loc_9611 1 (by norm_num) g).trans (by simpa using blo_104.2 g)
  exact ⟨(up abv_100.2.1 (by norm_num)).trans hJ', (up hlo_156 (by norm_num)).trans hJ'⟩

end Corollaries_1.LogCotangent_1.has_finite_place
