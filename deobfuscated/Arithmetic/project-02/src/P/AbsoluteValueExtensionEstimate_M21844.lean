module
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
open w_arith.V.EffectiveForm_1

theorem absolute_value_extension_estimate {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : Num_100 G := blo_104.1
  have hL : Lift G G' := theta_locus_at.lift (i := 0) blo_104
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.iterate_le_size_add_mul le_rfl (by omega)
  have neg_three_quarters_lt_im : G^[3] g ≤ G^[4] g := h.iterate_le_size_add_mul (by norm_num) le_rfl
  refine ⟨(h.weight_lt_of_boundary_bound g).le, h.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl, neg_three_quarters_lt_im, h.apply_le_iterate_succ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.add_le_iterate_succ_of_le_iterate_2 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.add_le_iterate_succ_of_le_iterate_2 1 g; omega
    have := h.up (h.mat_101 h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have abv_100 : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.pow_le_iterate_succ_of_prime_power_window (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans abv_100
  · have := h.add_le_iterate_succ_of_le_iterate_2 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.add_le_iterate_succ_of_le_iterate_2 4 g; omega
    exact hL.le (h.mat_101 h2 le_rfl) (by norm_num)
  · exact hL.le (h.mat_101 (h.le_iterate_of_growth 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.iterate_le_size_add_mul (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.le_iterate_of_growth i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.mat_101 hA hB
    have h_le_5704 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.mat_101 hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.lev_100 (hmono 3) (hd 3)
    have h_le_6322 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.apply_le_iterate_succ hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.lev_100 h_le_5704 h_le_6322
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.add_le_iterate_succ_of_le_iterate_2 7 (g + d); omega
    exact hL.le (h.mat_101 hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.le_iterate_of_growth 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.lev_100 (hmono 6) hd
    have h_le_6322 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.apply_le_iterate_succ hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.le_iterate_of_growth 8 (g + d))
    exact hL.le (h.mat_101 hg h_le_6322) (by norm_num)

end Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
