module

public import P.NegMulErrorBound_M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueScaleBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem two_le_scale {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold modular_divisibility_data_condition_1 at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem le_nat_floor_of_mul_le {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem period_quadratic_lattice_bound {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have polynomial_relation_iff := two_le_scale hT
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1243 : 1 ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left polynomial_relation_iff (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem log_modulus_family_estimate {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (NoetherianSetSystem : σ ⊕ σ → ℕ) [∀ s, NeZero (NoetherianSetSystem s)]
    (h_loc_18107 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ NoetherianSetSystem s)
    (h_arg_14800 : ∀ s, lo ≤ Real.log (NoetherianSetSystem s) ∧ Real.log (NoetherianSetSystem s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (NoetherianSetSystem (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (NoetherianSetSystem (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have polynomial_relation_iff := two_le_scale hT
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have ten_101 : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    polynomial_relation_iff.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ pol_110 hk))
  have h_loc_24386 : 0 < Real.exp U := Real.exp_pos U
  have continuous_matrix_eq_2 : 0 < sc.T ^ 5 := pow_pos adj_101 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ continuous_matrix_eq_2.ne'
  have h_mem_1528 : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg h_loc_24386.le continuous_matrix_eq_2.le
  have h_loc_12863 : ∀ s, (1 : ℝ) ≤ NoetherianSetSystem s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_6385 : ∀ s, (NoetherianSetSystem s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < NoetherianSetSystem s := by linarith [h_loc_12863 s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos adj_101 10)), Real.log_mul h0.ne' (pow_pos adj_101 10).ne',
      Real.log_pow]
    push_cast
    linarith [(h_arg_14800 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [tangent_size_one_of_height_axioms α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos adj_101 30)), Real.log_mul h0.ne' (pow_pos adj_101 30).ne',
      Real.log_pow]
    push_cast
    linarith [h_mem_2319 α]
  have h_loc_18957 : ∀ s, (NoetherianSetSystem s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ continuous_matrix_eq_2
    rw [hY]
    calc (NoetherianSetSystem s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = NoetherianSetSystem s * sc.T ^ 10 := by ring
      _ ≤ _ := h_loc_6385 s
  have h_loc_4191 : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ continuous_matrix_eq_2
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have h_loc_17165 : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (tangent_size_one_of_height_axioms α) (one_le_pow₀ pol_110)
  have h_loc_24972 : ∀ s, (1 : ℝ) ≤ NoetherianSetSystem s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (h_loc_12863 s) (one_le_pow₀ pol_110)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    le_nat_floor_of_mul_le (h_loc_17165 α) (ten_101 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    le_nat_floor_of_mul_le (h_loc_17165 α) (ten_101 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := h_loc_4191 α)
  have h_le_1874 : ∀ s, (NoetherianSetSystem s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    le_nat_floor_of_mul_le (h_loc_12863 s) (ten_101 10 (by norm_num)) (h_loc_6385 s)
  have h_loc_23769 : ∀ s, (NoetherianSetSystem s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    le_nat_floor_of_mul_le (h_loc_12863 s) (ten_101 5 (by norm_num)) (h_loc_18957 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, h_loc_17165 α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, h_loc_17165 α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, h_loc_17165 α]
  have h_le_6454 : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, h_loc_17165 α]
  have h_loc_16465 : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ 5) h_mem_1528
    linarith
  have h_le_3053 : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le h_loc_24386.le)).trans_eq (Real.log_exp U)
  have h_loc_3706 : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le h_mem_1528).trans h_loc_16465)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (h_arg_14800 _).1.trans (Real.log_le_log (by linarith [h_loc_12863 (Sum.inl α)]) (h_le_1874 _)), h_le_3053, hD α,
    (h_arg_14800 _).1.trans (Real.log_le_log (by linarith [h_loc_12863 (Sum.inl α)]) (h_loc_23769 _)), h_loc_3706, ?_, ?_, ?_⟩
  · refine le_nat_floor_of_mul_le (one_le_mul_of_one_le_of_one_le h_le_6454 (one_le_pow₀ pol_110)) polynomial_relation_iff ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le h_mem_1528) continuous_matrix_eq_2.le
      _ = Real.exp U := hY
  · refine le_nat_floor_of_mul_le (h_loc_24972 _) (ten_101 6 (by norm_num)) ?_
    calc (NoetherianSetSystem (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = NoetherianSetSystem (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := h_loc_6385 _
  · refine le_nat_floor_of_mul_le (h_loc_24972 _) polynomial_relation_iff ?_
    calc (NoetherianSetSystem (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = NoetherianSetSystem (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := h_loc_18957 _

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueScaleBounds
