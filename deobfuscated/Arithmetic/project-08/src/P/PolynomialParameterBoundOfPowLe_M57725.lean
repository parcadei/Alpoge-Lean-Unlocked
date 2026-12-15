module
public import P.IntegralHeightCondition_M15122
import P.Jump_M35996
import P.ExistsKernelRelation_M77468

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma pol_103 {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := polynomial_presentation_property G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have h_le_8729 : n + n ≤ G^[1] n := (h_arg_3746 0 n n n h0 h0).1
  have h_loc_23523 : 2 ^ n ≤ G^[1] n := (h_arg_3746 0 n n n h0 h0).2.2.2.1
  have h_loc_13632 : 2 ^ n * n ≤ G^[2] n := (h_arg_3746 1 n _ _ h_loc_23523 h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (h_arg_3746 2 n _ _ h_loc_13632 h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (h_arg_3746 1 n _ _ h_le_8729 h_le_8729).2.2.2.2.1
  have h_loc_20182 : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (h_arg_3746 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (h_arg_3746 1 n _ _ h1 h_le_8729).2.2.1
  have h_le_377 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (h_arg_3746 4 n _ _ h_loc_20182 (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have h_le_3014 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (h_arg_3746 5 n _ _ h_le_377 (h_le_8729.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := h_le_3014
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem integral_extension_bound_1 : integral_solution_condition := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact exists_bounded_nonzero_integer m (by omega) _ (pol_103 hGG' m (by omega)) φ H hsq hH

end Corollaries_1.Integral
