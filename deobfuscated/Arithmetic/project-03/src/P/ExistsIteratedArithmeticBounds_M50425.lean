module
public import P.HeightBoundOfDegreewiseEstimate_M32888
public import P.ProductComparisonOfNeZero_M27789

@[expose] public section

noncomputable section

open NumberField Module
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

private lemma geometric_power_sum_bound (d D : ℕ) (hD : 1 ≤ D) :
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤
      ((d * 2 ^ ((d + 1) * d) + 1 : ℕ) : ℝ) * (D : ℝ) ^ (d * 2 ^ ((d + 1) * d) + 1) := by
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have h_loc_5629 : ∀ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have local_valuation_transfer_of_variable_family : i < d := Finset.mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ Finset.range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (Finset.sum_le_sum h_loc_5629)
    _ = (c : ℝ) * (D : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
        push_cast
        ring

private lemma exponential_degree_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b d : ℕ} (hd : d ≤ G^[i] b) :
    d * 2 ^ ((d + 1) * d) + 1 ≤ G^[i + 5] b := by
  have h1 : d + 1 ≤ G^[i + 1] b := hG.step_succ_le_step hd
  have h2 : (d + 1) * d ≤ G^[i + 2] b := hG.mat_101 h1 (hG.up hd (by omega))
  have h3 : 2 ^ ((d + 1) * d) ≤ G^[i + 3] b := hG.two_pow_succ_le_of_scale_separation h2
  have h4 : d * 2 ^ ((d + 1) * d) ≤ G^[i + 4] b := hG.mat_101 (hG.up hd (by omega)) h3
  exact hG.step_succ_le_step h4

theorem exists_iterated_arithmetic_bounds {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} (K : Type) [Field K] [NumberField K]
    (hd : finrank ℚ K ≤ G^[i] b) :
    ∃ κ : ℝ, 1 ≤ κ ∧ κ ≤ (G^[i + 6] b : ℕ) * ((discr K).natAbs : ℝ) ^ G^[i + 6] b ∧ real_scale_condition_1 K κ ∧
      absolute_value_bound_at_level K (⌈8 * κ⌉₊ ^ finrank ℚ K) := by
  obtain ⟨θ, hθ, hH⟩ := number_field_extension_theorem_2 K
  have hD1 : (1 : ℝ) ≤ (discr K).natAbs := one_le_abs_discr K
  have hD : 1 ≤ (discr K).natAbs := by exact_mod_cast hD1
  set d := finrank ℚ K
  set c := d * 2 ^ ((d + 1) * d) + 1
  have hc : c ≤ G^[i + 6] b := hG.up (exponential_degree_le_iterate hG hd) (by omega)
  refine ⟨1 + ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j, ?_, ?_,
    intermediate_field_bound_7 number_field_intermediate_bound K θ _ hθ hH,
    intermediate_field_reduction number_field_intermediate_bound K θ _ hθ hH⟩
  · have : 0 ≤ ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · refine (geometric_power_sum_bound d _ hD).trans ?_
    have hc' : (c : ℝ) ≤ (G^[i + 6] b : ℕ) := by exact_mod_cast hc
    gcongr

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
