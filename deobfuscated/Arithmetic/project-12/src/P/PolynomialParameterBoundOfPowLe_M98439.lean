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

lemma finite_scale_estimate {b μ e A E D k₀ W₀ v₁ : ℕ} (H : IterateUpperBound V DifferentialGeneratingSystem T h i₀ i₁ K b μ e A E D k₀ W₀ v₁) (hF : DifferentialGeneratingSystem.Flat i₀ i₁ h)
    (K1 : 1 ≤ K) (mu_ne_zero : 0 < μ) (odd_box_size_mul_square : e ≤ E) (A2 : 2 ≤ A) (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ compact_chart_density_gluing W k → A ^ j * D * compact_chart_density_gluing W k ≤ 2 ^ T →
    finite_size_condition_1 DifferentialGeneratingSystem T h i ⟨j * E, K * (A ^ j * D * compact_chart_density_gluing W k), K * (A ^ j * D * compact_chart_density_gluing W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * compact_chart_density_gluing W k⟩
      W (2 ^ (2 * k)) (b * k) := by
  have plain : ∀ j i W k, i₀ ≤ i → i + j * E ≤ i₁ → k ≤ k₀ →
      finite_size_condition_1 DifferentialGeneratingSystem T h i ⟨j * E, K * (A ^ j * D * compact_chart_density_gluing W k), K * (A ^ j * D * compact_chart_density_gluing W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * compact_chart_density_gluing W k⟩
        W (2 ^ (2 * k)) (b * k) := fun j i W k hi hi' hk => by
    refine finite_size_condition_1.mono (finite_size_condition_1.finite_family_of_curried_bounds le_rfl) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (flat_on_subinterval hF hi hi')
      le_rfl le_rfl le_rfl
    calc W * (1000 * 2 ^ (2 * k) * (b * k + 1) * (2 * k + 1) ^ 2)
        ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr
          · linarith [b.zero_le, k.zero_le]
          · omega
      _ = 1 * (1 * (4000 * (b + 1)) * compact_chart_density_gluing W k) * (k₀ + 1) ^ 2 := by rw [compact_chart_density_gluing]; ring
      _ ≤ K * (A ^ j * D * compact_chart_density_gluing W k) * (k₀ + 1) ^ 2 := by gcongr; exact Nat.one_le_pow _ _ (by omega)
  induction j with
  | zero => exact fun i W k hi hi' hk _ _ _ _ => plain 0 i W k hi hi' (by simp at hk; omega)
  | succ j ih =>
    intro i W k hi hi' hk hT hW wed_100 hvol
    rcases le_or_gt k k₀ with hk₀ | hk₀
    · exact plain _ i W k hi hi' hk₀
    have A1 : 1 ≤ A ^ j := Nat.one_le_pow _ _ (by omega)
    have a1 : 2 * (D * compact_chart_density_gluing W k) ≤ A ^ (j + 1) * D * compact_chart_density_gluing W k :=
      calc 2 * (D * compact_chart_density_gluing W k) = 1 * 2 * D * compact_chart_density_gluing W k := by ring
        _ ≤ A ^ j * A * D * compact_chart_density_gluing W k := by gcongr
    obtain ⟨W', tez_100, twm_100, analytic_tensor_entry, B⟩ := H i W k hi hk₀ hT hW wed_100 (by omega)
    have a2 : 2 * (A ^ j * D * compact_chart_density_gluing W' (k / μ)) ≤ A ^ (j + 1) * D * compact_chart_density_gluing W k :=
      calc 2 * (A ^ j * D * compact_chart_density_gluing W' (k / μ)) = A ^ j * D * (2 * compact_chart_density_gluing W' (k / μ)) := by ring
        _ ≤ A ^ j * D * (A * compact_chart_density_gluing W k) := by gcongr
        _ = _ := by ring
    rw [add_one_mul] at hi'
    have B' := B _ (by simpa only [add_assoc] using hi') (ih (i + e) W' (k / μ) (by omega) (by omega)
      ((Nat.div_lt_iff_lt_mul mu_ne_zero).2 hk) ((Nat.div_le_self _ _).trans hT) (hW.trans tez_100) (wed_100.trans twm_100) (by omega))
    refine finite_size_condition_1.mono B' ?_ (flat_on_subinterval hF hi (by simpa only [add_one_mul] using hi')) le_rfl le_rfl le_rfl
    generalize A ^ (j + 1) * D * compact_chart_density_gluing W k = y, A ^ j * D * compact_chart_density_gluing W' (k / μ) = y', D * compact_chart_density_gluing W k = y'' at *
    have a3 : y' + y'' ≤ y := by omega
    have le_one_sub_inv_mul := Nat.mul_le_mul_left K a3
    have iterate_two_pow_le_ack := Nat.mul_le_mul_right ((k₀ + 1) ^ 2) le_one_sub_inv_mul
    have iterate_ack_le_higher_ack : K * y'' ≤ K * y'' * (k₀ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add, bilinear_operation_bound, add_one_mul]
    rw [mul_add] at le_one_sub_inv_mul iterate_two_pow_le_ack
    rw [add_mul] at iterate_two_pow_le_ack
    omega

lemma exists_separable_polynomial_relation {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (deformed_anticommutator : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  have a1 : 1 ≤ a ^ e := Nat.one_le_pow _ _ a0
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * a ^ e * d * d := ⟨_, rfl⟩
  have h1 : r ≤ x ^ r := (Nat.lt_pow_self deformed_anticommutator).le
  have h2 : 2 * a ^ e * d ≤ x ^ r / d := (Nat.le_div_iff_mul_le d0).2 (hr ▸ h1)
  have h3 := Nat.lt_mul_div_succ (x ^ r) d0
  have h4 : 2 ≤ x ^ r / d := le_trans (by nlinarith) h2
  refine ⟨r, x ^ r / d, by rw [hr]; positivity, h4, Nat.mul_div_le _ _, ?_⟩
  generalize x ^ r / d = μ at *
  calc (a * c ^ r) ^ e = a ^ e * (c ^ e) ^ r := by rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ r := by gcongr
    _ ≤ a ^ e * (d * (2 * μ)) := Nat.mul_le_mul_left _ (h3.le.trans (by gcongr; omega))
    _ = 2 * a ^ e * d * μ := by ring
    _ ≤ μ * μ := by gcongr
    _ = μ ^ 2 := (sq μ).symm

lemma pow_log_succ_le_sq {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (map_zeta_ratio_inv_action : 1 ≤ z) (hz : A ≤ z) :
    A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  rw [pow_succ, sq]
  refine Nat.mul_le_mul ?_ hz
  rcases k.eq_zero_or_pos with rfl | com_109
  · simpa using map_zeta_ratio_inv_action
  refine (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).1 (le_trans ?_ hk)
  calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm ..
    _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
    _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm ..
    _ ≤ k ^ 2 := by gcongr; exact Nat.pow_log_le_self μ com_109.ne'

lemma pol_103 {l : ℕ} (exists_square_decomposition_of_quartic : 2 ≤ l) (a : ℕ) : a ≤ l ^ a := (Nat.lt_pow_self exists_square_decomposition_of_quartic).le

lemma le_two_pow_mul {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (pol_103 le_rfl a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ l1))

lemma pow_mul_le_two_pow_1 {x a n T l : ℕ} (exi_119 : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) :=
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr ?_ * (?_ * (?_ * (?_ * ?_) ^ 5))
        · exact (Nat.pow_le_pow_left (pol_103 le_rfl x) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
        · exact hn.trans hT
        · exact le_two_pow_mul (by omega) a
        · exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos exi_119)
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring

lemma multiplier_le_cubic {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : eta_100 y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 := (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow one_lt_two _)
  rw [eta_100, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3

end FiniteFamily_1
end
end Ari_102.PolynomialEliminationData
