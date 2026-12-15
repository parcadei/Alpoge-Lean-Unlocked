module
public import P.NumberFieldPolynomialCondition_M04412
public import P.Jump_M35996
public import P.MemBinaryPadicWeightFiltrationOfLe_M02223

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

namespace paired_lift_criterion

theorem depth_le_explicit_bound {G : ℕ → ℕ} (hG : Num_100 G) {g s n : ℕ} (hs : s ≤ g) :
    g + n + 2 * (s + 1) * n ≤ G^[3] (g + n) := by
  have h₂ : 2 * (s + 1) ≤ G^[1] (g + n) := by
    have hb := hG.2 (g + n)
    have h2 : 2 * (s + 1) ≤ (g + n + 2) ^ (g + n + 2) :=
      calc 2 * (s + 1) ≤ (g + n + 2) ^ 2 := by rw [sq]; nlinarith [Nat.zero_le (g + n), Nat.zero_le s]
        _ ≤ (g + n + 2) ^ (g + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h2.trans hb
  have hn : n ≤ G^[1] (g + n) := (by omega : n ≤ g + n).trans (hG.le_iterate_of_growth 1 _)
  have h₁ : 2 * (s + 1) * n ≤ G^[2] (g + n) := hG.mat_101 h₂ hn
  exact hG.lev_100 (hG.le_iterate_of_growth 2 _) h₁

theorem local_log_height_sum_bound {G : ℕ → ℕ} (hG : Num_100 G) {g n k a D' : ℕ} (hD : D' ≤ G^[4] (g + n)) :
    a * k + D' ≤ G^[5] (g + n + k + a) := by
  have hak : a * k ≤ G^[4] (g + n + k + a) :=
    hG.up (hG.mat_101 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)) (by norm_num)
  have hD' : D' ≤ G^[4] (g + n + k + a) := hD.trans (hG.iterate_le_size_add_mul le_rfl (by omega))
  exact hG.lev_100 hak hD'

theorem add_mul_le_window_twice {G : ℕ → ℕ} (hG : Num_100 G) {g s n k a : ℕ} (hs : s ≤ g) :
    s + n + a * k ≤ G^[2] (g + n + k + a) := by
  have h₀ : s + n ≤ G^[1] (g + n + k + a) := (by omega : s + n ≤ g + n + k + a).trans (hG.le_iterate_of_growth 1 _)
  have h₁ : a * k ≤ G^[1] (g + n + k + a) := hG.mat_101 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)
  exact hG.lev_100 h₀ h₁

end paired_lift_criterion

open paired_lift_criterion in
theorem paired_lift_criterion_holds : paired_lift_criterion := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hG : Num_100 G := hL.1
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_le_8300, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_le_1990 : D' ≤ G^[4] (g + n) := by
    have := hG.apply_le_iterate_succ (depth_le_explicit_bound hG (n := n) hs)
    exact h_le_8300.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨D', hL.le h_le_1990 (by norm_num), fun k a => ?_⟩
  obtain ⟨e₀, h_arg_14179, he₀⟩ := elim s n (a * k) hn
  have h_le_7448 : e₀ ≤ G^[3] (g + n + k + a) := by
    have := hG.apply_le_iterate_succ (add_mul_le_window_twice hG (n := n) (k := k) (a := a) hs)
    exact h_arg_14179.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨max e₀ (a * k + D'), hL.le (max_le (hG.up h_le_7448 (by norm_num)) (local_log_height_sum_bound hG h_le_1990)) (by norm_num),
    fun p _ hp c hc Q₀ h_monic_37 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, hme_112⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (Q₀ ^ a) (pow_ne_zero a h_monic_37) (pow_mem_weight_filtration_2 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, exists_weighted_homogeneous_monic_relation.trans (le_max_left _ _), h_loc_16210, fun i =>
    ⟨mem_binary_padic_weight_filtration_of_le (hme_112 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (pow_mem_weight_filtration_2 hR₀ a) (projective_image_polynomial_criterion 𝓜 κ hF a) (J i) (hme_112 i).1
  exact ⟨R', mem_binary_padic_weight_filtration_of_le hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
