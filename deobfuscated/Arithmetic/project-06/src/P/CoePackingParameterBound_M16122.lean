import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem packing_parameter_bounds {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (blo_104 : 0 < J)
    (h : ConstantTuple_1.packing_polynomial_bounds s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ derivation_finset_prod (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem packing_polynomial_coordinate_bound {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (blo_104 : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : ConstantTuple_1.packing_polynomial_bounds s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, h_ne_zero_669, hγ⟩ := h.2.2 j hj
  refine ⟨h_ne_zero_669, ?_⟩
  have h_loc_5629 : ∀ f, (g j f : ℝ) * (derivation_finset_prod (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ derivation_finset_prod (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : derivation_finset_prod (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ blo_104]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 blo_104.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (derivation_finset_prod (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => h_loc_5629 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have val_151 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem coe_packing_parameter_bound (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold packing_parameter_bound_1
  push_cast
  ring

theorem ceil_packing_parameter_mul_le {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(packing_parameter_bound_1 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [coe_packing_parameter_bound]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem relative_derivation_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : IsRelativeDerivation_1 n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_packing_parameter_mul_le (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold IsRelativeDerivation_1
  linarith

theorem level_weight_mul_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_ne_zero_669 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : level_operator_weight n k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ transform_filtered_polynomial k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlo_118 : (0 : ℝ) < (packing_parameter_bound_1 n k : ℝ) := by rw [coe_packing_parameter_bound]; positivity
  have hr0 : (0 : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * γ i := mul_nonneg hlo_118.le h_ne_zero_669
  have hD1 : (IsRelativeDerivation_1 n k γ i : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold IsRelativeDerivation_1
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have analytic_norm_bound_eq : (IsRelativeDerivation_1 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast relative_derivation_le hk hn hγ
  have hA : 1 / (packing_parameter_bound_1 n k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (packing_parameter_bound_1 n k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ)
        ≤ 1 / (packing_parameter_bound_1 n k : ℝ) * ((packing_parameter_bound_1 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [coe_packing_parameter_bound]
          field_simp
  have hB : inv_forty_mul_sixth_power k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ inv_forty_mul_sixth_power k := by unfold inv_forty_mul_sixth_power; positivity
    calc inv_forty_mul_sixth_power k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ inv_forty_mul_sixth_power k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left analytic_norm_bound_eq hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold inv_forty_mul_sixth_power
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (diagonal_homeomorph k : ℝ) := by unfold diagonal_homeomorph; push_cast; positivity
  unfold level_operator_weight transform_filtered_polynomial
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (diagonal_homeomorph k : ℝ) - (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * (IsRelativeDerivation_1 n k γ i : ℝ)) / (diagonal_homeomorph k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem proof_of_polynomial_substitution_condition : filtered_transform_degree_constraints := by
  intro ι κ φ _ _ _ n s k hφ hn hnk integral_transform_congruence J z ρ u g τ γ blo_104 h
  have hk : 1 ≤ k := by omega
  have matrix_comparison_of_local_data : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := packing_parameter_bounds blo_104 h l
    have hr0 : (0 : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold exists_integral_lift_of_integer
    apply Nat.ceil_le.2
    rw [coe_packing_parameter_bound]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨h_ne_zero_669, hγ⟩ := packing_polynomial_coordinate_bound blo_104 hφ h hi
    refine ⟨h_ne_zero_669, hγ, ?_, ?_, level_weight_mul_le hk hnk h_ne_zero_669 hγ⟩
    · unfold IsRelativeDerivation_1
      push_cast
      linarith [Nat.le_ceil ((packing_parameter_bound_1 n k : ℝ) * γ i)]
    · have hc := ceil_packing_parameter_mul_le (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
      have e : triple_packing_mul_cube n k = 12 * ((n + 1) * k ^ 5) := by unfold triple_packing_mul_cube packing_parameter_bound_1; ring
      rw [e]
      unfold IsRelativeDerivation_1
      linarith
  · have evr_100 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have blm_100 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
    have def_100 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
    have e : triple_packing_mul_cube n k = 12 * ((n + 1) * k ^ 5) := by unfold triple_packing_mul_cube packing_parameter_bound_1; ring
    rw [e]
    unfold trace_projected_ad_mul_ad
    linarith

end w_arith.E.finsupp_integer_weight_compatibility
