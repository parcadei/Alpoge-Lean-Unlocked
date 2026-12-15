module
public import P.ExistsNormalizedGenericPoint_M71067

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Height number_field_polynomial_2

private theorem prime_part_dvd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (arithmetic_support_bound S A : ℤ) ∣ A := by
  unfold arithmetic_support_bound
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' eva_108
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr eva_108)).pow

private theorem prime_product_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < arithmetic_support_bound S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem arithmetic_product_le_degree_bound {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    w_arith.derivation_finset_prod x ≤ 2 * Real.log N + 1 := by
  unfold w_arith.derivation_finset_prod
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have exh_100 : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at exh_100
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem exists_rational_bezout_data (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = arithmetic_support_bound S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, w_arith.derivation_finset_prod (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (arithmetic_support_bound S A : ℤ) with hu
  have h_ne_zero_1198 : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have h_lt_849 : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have h_lt_89 : 0 < u := by rw [hu]; exact_mod_cast prime_product_pos hS A
  have h_loc_7565 : u ∣ A := prime_part_dvd hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := h_loc_7565
  have valuation_polynomial_data : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := valuation_polynomial_data
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have h_loc_9115 : l * B + m * u = 1 := by
    have height_ratio_le : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * height_ratio_le
  have hlo_200 : 0 ≤ l := Int.emod_nonneg b h_lt_89.ne'
  have hlu : l < u := Int.emod_lt_of_pos b h_lt_89
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have h_ne_zero_1020 : A₁ ≠ 0 := by
    rintro rfl
    exact h_ne_zero_1198 (by rw [hA₁, mul_zero])
  have h_loc_11142 : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos h_lt_89]
  have h_le_6703 : 1 ≤ |A₁| := Int.one_le_abs h_ne_zero_1020
  have h_le_5357 : u ≤ |A| := by nlinarith
  have h_le_7952 : |A₁| ≤ |A| := by nlinarith
  have h_le_1496 : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos h_lt_89]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], h_lt_849, hcop, ?_, rfl, hA₁, h_loc_9115, hlo_200, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have exi_122 : |A| ≤ 2 * (N : ℤ) := by linarith
    have evr_100 : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos h_lt_849]; linarith
    have blm_100 : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos h_lt_89]; linarith
    have def_100 : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have par_102 : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg hlo_200]; linarith
    have auxiliary_height_bound : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine arithmetic_product_le_degree_bound hN1 ?_
    fin_cases i
    exacts [exi_122, evr_100, blm_100, def_100, par_102, auxiliary_height_bound]

theorem dedekind_extension_condition_holds_3 : exists_height_bounded_integer_sextuple := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩ := exists_rational_bezout_data X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, h_loc_102⟩⟩
  unfold dedekind_coefficient_condition
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩

end w_arith.AbelianHeights_1
