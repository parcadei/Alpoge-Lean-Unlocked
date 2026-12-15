import P.AtlasEndomorphism_M69338

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem ceil_monomial_count_mul_le {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(monomial_count_1 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (monomial_count_1 n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold monomial_count_1; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem weight_index_bounds (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (h_ne_zero_669 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (weight_index_bound n k γ i : ℝ) ≤ monomial_count_1 n k * γ i + (n + 1) * k ∧
      weight_index_bound n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_monomial_count_mul_le (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold weight_index_bound
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (monomial_count_1 n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold weight_index_bound
    omega

theorem polynomial_weight_estimate_1 (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {integral_transform_congruence : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (blo_104 : 0 < J) (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (weighted_coordinate_degree n k τ l : ℝ) ≤ monomial_count_1 n k * τ l + 1 ∧
      weighted_coordinate_degree n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (monomial_count_1 n k : ℝ) * γ i + n
      * k ≤ weight_index_bound n k γ i ∧
      n * k + weight_index_bound n k γ i ≤ atlas_endomorphism_degree_bound n k ∧
      degree_weight_1 n k * weight_index_bound n k γ i ≤ weighted_coefficient k γ i) ∧
    4 * atlas_endomorphism_degree_bound n k + 2 * k ≤ polynomial_degree_bound_12 k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (monomial_count_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold monomial_count_1; push_cast; ring
  have hE : atlas_endomorphism_degree_bound n k = 12 * ((n + 1) * k ^ 5) := by unfold atlas_endomorphism_degree_bound monomial_count_1; ring
  have h_le_7234 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h_le_1280, hτ⟩ := hC.1 l
    have mul_map_div_of_fixed : 0 ≤ w_arith.derivation_finset_prod (z l) := Real.log_nonneg (le_max_left _ _)
    have h_le_4907 : 0 ≤ τ l := by nlinarith
    refine ⟨h_le_4907, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (monomial_count_1 n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, h_ne_zero_669, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (w_arith.derivation_finset_prod (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have mul_map_div_of_fixed : 0 ≤ w_arith.derivation_finset_prod (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ blo_104]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h_loc_9386 : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, analytic_norm_bound_eq⟩ := weight_index_bounds hk hnk h_ne_zero_669 h_loc_9386
    refine ⟨h_ne_zero_669, h_loc_9386, ?_, ?_, ?_⟩
    · unfold weight_index_bound
      push_cast
      linarith [Nat.le_ceil ((monomial_count_1 n k : ℝ) * γ i)]
    · have hc := ceil_monomial_count_mul_le (n := n) h_loc_9386
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold weight_index_bound
      omega
    · have matrix_geometry_eq : (weight_index_bound n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast analytic_norm_bound_eq
      have hA : 1 / (monomial_count_1 n k : ℝ) * weight_index_bound n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (weight_index_bound n k γ i : ℝ) ≤ monomial_count_1 n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * monomial_count_1 n k := by rw [hr]; field_simp
      have hB : degree_constant_2 k * weight_index_bound n k γ i ≤ 1 / (4 * k) :=        by
        calc degree_constant_2 k * weight_index_bound n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold degree_constant_2; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold degree_weight_1 weighted_coefficient
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold polynomial_index_bound_2; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold polynomial_degree_bound_12
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end ExplicitBounds_1.polynomial_lifting_property
