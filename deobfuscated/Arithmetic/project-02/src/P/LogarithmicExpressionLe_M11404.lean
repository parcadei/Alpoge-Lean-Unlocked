import P.ExistsChartForParameterFiber_M53953
import P.ResidueCongrMul_M67842

noncomputable section

namespace w_arith.ExtensionMatrices
namespace subfield_condition

open MvPolynomial Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

theorem logarithmic_expression_le (N : ℕ) : EffectiveHeightBounds.paired_integrals_eq_diagonal ((Finset.range (N + 1)).subtype Nat.Prime) ≤ (N + 1) * N := by
  unfold EffectiveHeightBounds.paired_integrals_eq_diagonal
  calc ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, Real.log ((q : ℕ) : ℝ)
      ≤ ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, (N : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h_loc_10654 : (q : ℕ) ≤ N := by
          have h := Finset.mem_subtype.1 hq
          rw [Finset.mem_range] at h
          omega
        have tan_101 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
        have h_loc_8029 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h_loc_10654
        linarith [Real.log_le_sub_one_of_pos tan_101]
    _ = ((Finset.range (N + 1)).subtype Nat.Prime).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * N := by
        have h : ((Finset.range (N + 1)).subtype Nat.Prime).card ≤ N + 1 := by
          rw [Finset.card_subtype]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h' : (((Finset.range (N + 1)).subtype Nat.Prime).card : ℝ) ≤ N + 1 := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)

theorem add_fraction_le_fraction {J A : ℝ} {g g₂ : ℕ} (hg : g + 1 ≤ g₂) (h_ne_zero_861 : 0 ≤ A)
    (hA : ((g + 1) * (g + 2) : ℝ) * A ≤ J) : A + J / (g₂ + 1) ≤ J / (g + 1) := by
  have blo_104 : 0 ≤ J := le_trans (by positivity) hA
  have hg' : ((g + 1 : ℕ) : ℝ) ≤ g₂ := by exact_mod_cast hg
  push_cast at hg'
  have h1 : J / (g₂ + 1) ≤ J / (g + 2) := div_le_div_of_nonneg_left blo_104 (by positivity) (by linarith)
  have h2 : A ≤ J / ((g + 1) * (g + 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_comm (((g : ℝ) + 1) * (g + 2)) A]
  have h3 : J / (g + 1) = J / (g + 2) + J / ((g + 1) * (g + 2)) := by
    field_simp
    ring
  linarith

theorem quadratic_size_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {g g' N c : ℕ} (hg : g ≤ g') (hN : N ≤ G^[3] g)
    (hc : c ≤ G^[3] g) : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G' g' := by
  have hG := hL.1
  have h0 : g + 3 ≤ G^[3] g := hG.add_le_iterate_succ_of_le_iterate_2 3 g
  have h1 : N + 1 ≤ G^[4] g := hG.lev_100 hN (by omega)
  have h2 : (N + 1) * N ≤ G^[5] g := hG.mat_101 h1 (hG.up hN (by norm_num))
  have h3 : 2 * N ≤ G^[4] g := by rw [two_mul]; exact hG.lev_100 hN hN
  have h4 : (N + 1) * N + 2 * N ≤ G^[6] g := hG.lev_100 h2 (hG.up h3 (by norm_num))
  have h5 : (N + 1) * N + 2 * N + c ≤ G^[7] g := hG.lev_100 h4 (hG.up hc (by norm_num))
  have abv_100 : (g + 1) * (g + 2) ≤ G^[4] g := hG.mat_101 (by omega) (by omega)
  have h7 : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G^[8] g := hG.mat_101 (hG.up abv_100 (by norm_num)) h5
  exact hL.le (h7.trans (hG.iterate_le_size_add_mul le_rfl hg)) (by norm_num)

end subfield_condition
end w_arith.ExtensionMatrices
