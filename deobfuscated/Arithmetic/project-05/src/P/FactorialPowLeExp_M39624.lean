module
public import P.PrimeTorsionCondition_M61903

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private lemma factorial_smul_nonsingular {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    (hR : szpiro_pair_condition A B) (coefficient_norm_4 : weierstrass_relation_condition) (hL2 : weierstrass_height_condition) {p : ℕ}
    (hp : p ∈ exceptional_indices_2 A B) (Q : weierstrass_model A B) :
    ¬ affine_point_prime_condition p ((58).factorial • Q) := by
  simp only [exceptional_indices_2, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have h_loc_2611 : (p : ℤ) ∣ weierstrass_invariant A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 h_loc_2611 hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (weierstrass_invariant A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact coefficient_norm_4 A B hD p hpp h5 h_loc_2611 hA (m • Q)

private lemma double_iterate_factorial_nonsingular {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    (hR : szpiro_pair_condition A B) (coefficient_norm_4 : weierstrass_relation_condition) (hL2 : weierstrass_height_condition) {p : ℕ}
    (hp : p ∈ exceptional_indices_2 A B) (P : weierstrass_model A B) (c i : ℕ) :
    ¬ affine_point_prime_condition p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact factorial_smul_nonsingular hD hR coefficient_norm_4 hL2 hp _

private lemma nsmul_ne_zero_of_infinite_order {A B : ℤ} {P : weierstrass_model A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma injective_x_rep_smul {A B : ℤ} {P : weierstrass_model A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma one_le_exponential_difference (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
  have hc : 0 ≤ |C| := abs_nonneg C
  have ten_101 : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast ten_101
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have height_bound_prod := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma weierstrass_threshold_lower_bound :
    41 + 160 * |((elliptic_degree_bound_1 : ℕ) : ℝ)| ≤ ((weierstrass_cardinality_bound : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [weierstrass_cardinality_bound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma fac_100 {a s k S r h polynomial_index_type_3 coordinate_sublattice_2 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (h_le_3296 : 0 ≤ k * r) (blo_104 : 0 ≤ J) (aeval_factorization : 1 ≤ a / 20 - |polynomial_index_type_3| * (k * r))
    (h_loc_16021 : 2 * (a * |coordinate_sublattice_2|) ≤ J) (h_loc_7384 : a * s ≤ (k - 1) * (S * h) + polynomial_index_type_3 * k * r * J)
    (h_loc_18941 : J / 20 - coordinate_sublattice_2 ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - coordinate_sublattice_2) ≤ a * s := mul_le_mul_of_nonneg_left h_loc_18941 ha
  have h2 : polynomial_index_type_3 * (k * r) * J ≤ |polynomial_index_type_3| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self polynomial_index_type_3) h_le_3296) blo_104
  have h3 : J ≤ (a / 20 - |polynomial_index_type_3| * (k * r)) * J := le_mul_of_one_le_left blo_104 aeval_factorization
  have h4 : a * coordinate_sublattice_2 ≤ a * |coordinate_sublattice_2| := mul_le_mul_of_nonneg_left (le_abs_self coordinate_sublattice_2) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

private lemma weighted_norm_pos (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma one_le_weierstrass_difference (K m : ℕ) (hQ : weierstrass_polynomial_condition_3)
    (hF : weierstrass_prime_bound_condition elliptic_degree_bound_1) (coefficient_norm_4 : weierstrass_relation_condition) (hL2 : weierstrass_height_condition)
    (hS : weierstrass_log_prime_sum_lower_bound (weierstrass_degree_bound_2 K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((elliptic_degree_bound_1 : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) (hR : szpiro_pair_condition A B)
    (h_loc_16021 : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((weierstrass_degree_bound_2 K : ℕ) : ℝ)|) ≤
      weierstrass_height_1 A B)
    (P : weierstrass_model A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        weierstrass_height_1 A B ≤ binary_map_height P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have h_inj_175 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_loc_17124
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have h_loc_10887 : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [h_loc_17124, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← h_loc_10887]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [h_loc_10887]
    exact weighted_norm_pos m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with h_loc_17518
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ exceptional_indices_2 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ weierstrass_invariant A B ∧
      ∀ b (i : ℕ), ¬ affine_point_prime_condition p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [exceptional_indices_2, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ double_iterate_factorial_nonsingular hD hR coefficient_norm_4 hL2 hp P _ i⟩
  have h_loc_7384 := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ nsmul_ne_zero_of_infinite_order hP (hcpos b))
    (injective_x_rep_smul hP c hcpos h_inj_175) (exceptional_indices_2 A B) hT
  have hsum : ∑ b, binary_map_height (c b • P) = S * binary_map_height P := by
    rw [h_loc_17124, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at h_loc_7384
  have blo_104 : 0 ≤ weierstrass_height_1 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact fac_100 ha hK (by positivity) blo_104 hm h_loc_16021 h_loc_7384 (hS A B hD hR)

private lemma weierstrass_sum_estimate (K m S a : ℕ) (hQ : weierstrass_polynomial_condition_3)
    (hF : weierstrass_prime_bound_condition elliptic_degree_bound_1) (coefficient_norm_4 : weierstrass_relation_condition) (hL2 : weierstrass_height_condition)
    (hS : weierstrass_log_prime_sum_lower_bound (weierstrass_degree_bound_2 K))
    (hm : 41 + 160 * |((elliptic_degree_bound_1 : ℕ) : ℝ)| ≤ (m : ℝ))
    (h_loc_10887 : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    curve_prime_height_condition (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * weierstrass_degree_bound_2 K : ℕ) : ℝ) := by
  subst h_loc_10887 ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h_loc_21736 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have h_loc_7251 : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub h_loc_21736]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * weierstrass_degree_bound_2 K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((weierstrass_degree_bound_2 K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, h_loc_7251]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR h_loc_16021 P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [weighted_norm_pos m])
  · rw [hsize] at h_loc_16021
    rw [hden]
    exact one_le_weierstrass_difference K m hQ hF coefficient_norm_4 hL2 hS (one_le_exponential_difference _ _ hm) hD hR h_loc_16021 P hP

theorem weierstrass_prime_spec : weierstrass_prime_hypothesis := by
  intro K hQ hF coefficient_norm_4 hL2 hS
  exact weierstrass_sum_estimate K weierstrass_cardinality_bound ((fun _ : ℕ ↦ weierstrass_search_bound_1) K)
    ((fun _ : ℕ ↦ weierstrass_count_threshold) K) hQ hF coefficient_norm_4 hL2 hS weierstrass_threshold_lower_bound rfl rfl

end Corollaries_1
