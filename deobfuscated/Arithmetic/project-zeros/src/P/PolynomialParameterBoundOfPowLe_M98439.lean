module

public import P.CompactChartDensityGluing_M71124

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FiniteFamily_1

variable {V : Val} {DifferentialGeneratingSystem : Frame} {T h i₀ i₁ K : ℕ}

lemma finite_scale_estimate {b μ e A E D k₀ W₀ v₁ : ℕ} (H : IterateUpperBound V DifferentialGeneratingSystem T h i₀ i₁ K b μ e A E D k₀ W₀ v₁)
    (hF : DifferentialGeneratingSystem.Flat i₀ i₁ h) (K1 : 1 ≤ K) (mu_ne_zero : 0 < μ) (odd_box_size_mul_square : e ≤ E) (A2 : 2 ≤ A)
    (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ compact_chart_density_gluing W k → A ^ j * D * compact_chart_density_gluing W k ≤ 2 ^ T →
    finite_size_condition_1 DifferentialGeneratingSystem T h i ⟨j * E, K * (A ^ j * D * compact_chart_density_gluing W k), K * (A ^ j * D * compact_chart_density_gluing W k) * (k₀ + 1) ^ 2, 0,
      A ^ j * D * compact_chart_density_gluing W k⟩ W (2 ^ (2 * k)) (b * k) := by
  induction j <;> intro i W k hi hj hk hT hW wed_100 hY <;> rcases le_or_gt k k₀ with matrix_comparison_of_local_data | matrix_comparison_of_local_data
  any_goals
    guard_hyp matrix_comparison_of_local_data : k ≤ k₀
    refine finite_size_condition_1.mono (finite_size_condition_1.finite_family_of_curried_bounds (W := W) (N := 2 ^ (2 * k)) (b := b * k) (k := 2 * k) le_rfl)
      ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (flat_on_subinterval hF hi hj)
      le_rfl le_rfl le_rfl
    dsimp only
    calc _ ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr <;> [nlinarith; omega]
      _ = 1 * (1 * (4000 * (b + 1)) * compact_chart_density_gluing W k) * (k₀ + 1) ^ 2 := by unfold compact_chart_density_gluing; ring
      _ ≤ _ := by gcongr <;> first | assumption | exact Nat.one_le_pow _ _ (by omega)
  · simp at hk; omega
  rename_i j ih
  rw [add_one_mul] at hj
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = A ^ (j + 1) * D * compact_chart_density_gluing W k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = D * compact_chart_density_gluing W k := ⟨_, rfl⟩
  have h_loc_8089 : 2 * z ≤ Y := by
    rw [hz, hY', pow_succ, mul_assoc]
    exact Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le (Nat.one_le_pow _ _ (by omega)) A2)
  obtain ⟨W', hW', hv', hA', hs⟩ := H i W k hi matrix_comparison_of_local_data hT hW wed_100 (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = A ^ j * D * compact_chart_density_gluing W' (k / μ) := ⟨_, rfl⟩
  have h_loc_21959 : 2 * y ≤ Y := by
    rw [hy, hY', pow_succ]; linarith [Nat.mul_le_mul_left (A ^ j * D) hA']
  have B := ih (i + e) W' (k / μ) (by omega) (by omega)
    ((Nat.div_lt_iff_lt_mul mu_ne_zero).2 (by rwa [← pow_succ])) ((Nat.div_le_self _ _).trans hT)
    (hW.trans hW') (wed_100.trans hv') (by omega)
  rw [← hy] at B
  have hyz : y + z ≤ Y := by omega
  rw [← hY']
  refine finite_size_condition_1.mono (hs _ (by show i + (j * E + E) ≤ i₁; omega) B) ⟨?_, ?_, ?_, le_rfl, ?_⟩
    (flat_on_subinterval hF hi (by rw [add_one_mul]; omega)) le_rfl le_rfl le_rfl <;>
    simp only [component_add, cm_add, lower_sum_add, upper_sum_add, bilinear_operation_bound, add_one_mul, ← hz] <;>
    linarith [Nat.mul_le_mul_left K hyz,
      Nat.mul_le_mul_right ((k₀ + 1) ^ 2) (Nat.mul_le_mul_left K hyz),
      Nat.le_mul_of_pos_right (K * z) (by positivity : 0 < (k₀ + 1) ^ 2)]

lemma exists_separable_polynomial_relation {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (deformed_anticommutator : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = a ^ e * d := ⟨_, rfl⟩
  have mollify_support_and_fderiv : d ≤ m := hm ▸ Nat.le_mul_of_pos_left d (pow_pos a0 e)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = x ^ (2 * m) / d := ⟨_, rfl⟩
  have dot_product_singleton_words : 2 * m ≤ μ := by
    rw [hμ, Nat.le_div_iff_mul_le d0]
    have h2 : 2 * m ≤ 2 ^ m := by
      have := Nat.lt_pow_self (n := m - 1) (by norm_num : 1 < 2)
      have e2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    calc 2 * m * d ≤ 2 * m * (2 * m) := by gcongr; omega
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2 h2
      _ = 2 ^ (2 * m) := by ring
      _ ≤ x ^ (2 * m) := Nat.pow_le_pow_left deformed_anticommutator _
  refine ⟨2 * m, μ, by omega, by omega, hμ ▸ Nat.mul_div_le _ _, ?_⟩
  calc (a * c ^ (2 * m)) ^ e = a ^ e * (c ^ e) ^ (2 * m) := by
        rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ (2 * m) := by gcongr
    _ ≤ a ^ e * (d * (μ + 1)) := by gcongr; rw [hμ]; exact (Nat.lt_mul_div_succ _ d0).le
    _ ≤ a ^ e * (d * (2 * μ)) := by gcongr; omega
    _ = 2 * m * μ := by rw [hm]; ring
    _ ≤ μ ^ 2 := by rw [sq]; gcongr

lemma pow_log_succ_le_sq {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (map_zeta_ratio_inv_action : 1 ≤ z)
    (hz : A ≤ z) : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  have hL : A ^ Nat.log μ k ≤ z := by
    rcases Nat.eq_zero_or_pos k with rfl | com_109
    · simpa using map_zeta_ratio_inv_action
    rw [← Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm _ _ _
      _ ≤ (μ ^ 2) ^ Nat.log μ k := Nat.pow_le_pow_left hA _
      _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm _ _ _
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self μ (by omega)) _
      _ ≤ z ^ e := hk
  rw [pow_succ, sq]; exact Nat.mul_le_mul hL hz

lemma le_two_pow_mul {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right a l1))

lemma pow_mul_le_two_pow_1 {x a n T l : ℕ} (exi_119 : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) := by
  have hx : x ^ (l + 1) ≤ (2 ^ x) ^ (2 * l) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num : 1 < 2)).le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h7 : 7 ≤ 2 ^ l :=
    (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) exi_119)
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5))
      ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr
        · omega
        · exact le_two_pow_mul (by omega) a
    _ = 2 ^ ((2 * x + a + 11) * l) := by ring

lemma multiplier_le_cubic {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : eta_100 y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 : Nat.log 2 y ≤ g * l := (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) _).le
  unfold eta_100
  calc (Nat.log 2 y + 1) ^ 3 ≤ ((g + 1) * l) ^ 3 :=
        Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3
    _ = (g + 1) ^ 3 * l ^ 3 := mul_pow _ _ _

end FiniteFamily_1
end
end Ari_102.PolynomialEliminationData
