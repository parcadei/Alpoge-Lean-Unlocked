import P.HeightZero_M20233
import P.PairedDifferenceCoeffFormula_M61080
import P.PolynomialSizeNonneg_M94190

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section
variable {F : Type} [Field F] [NumberField F]

def integral_polynomial_height_bound_1 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((projective_coefficient P e : 𝓞 F) : F)
    ≤ B

private theorem integral_polynomial_height_bound_1.nonneg_of_invariant_approximation {P : (𝓞 F)[X][X]} {B : ℝ} (h : integral_polynomial_height_bound_1 P B) :
    0 ≤ B :=
  (house_nonneg_2 _).trans (h (0, 0))

private theorem house_mul_nat_cast_le {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (house_integer_mul_le _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, house_nat_cast_1, mul_comm]
  gcongr

private theorem house_antidiagonal_sum_le {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (house_sum_le_card_mul _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem integral_polynomial_height_bound_1.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : integral_polynomial_height_bound_1 P B) (hB : B ≤ B') :
    integral_polynomial_height_bound_1 P B' :=
  fun e => (h e).trans hB

theorem integral_polynomial_height_bound_1.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : integral_polynomial_height_bound_1 P B) (hQ :
    integral_polynomial_height_bound_1 Q C) :
    integral_polynomial_height_bound_1 (P + Q) (B + C) := fun e => by
  rw [projective_coefficient_add]
  exact (house_add_le_1 _ _).trans (add_le_add (hP e) (hQ e))

theorem integral_polynomial_height_bound_1.exi_106 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : integral_polynomial_height_bound_1 P B) : integral_polynomial_height_bound_1
    (-P) B := fun e => by
  rw [projective_coefficient_neg, house_neg_1]
  exact hP e

theorem integral_polynomial_height_bound_1.fg_adjoin_and_is_transcendence_basis {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : integral_polynomial_height_bound_1 P B) (hQ :
    integral_polynomial_height_bound_1 Q C) :
    integral_polynomial_height_bound_1 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.exi_106

theorem integral_polynomial_height_bound_1.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (height_bound_scaled_monomial : bidegree_le A T P) (hP :
    integral_polynomial_height_bound_1 P B)
    (hQ : integral_polynomial_height_bound_1 Q C) : integral_polynomial_height_bound_1 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.nonneg_of_invariant_approximation hQ.nonneg_of_invariant_approximation
  simp only [projective_coefficient, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine house_antidiagonal_sum_le (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (height_bound_scaled_monomial.1.trans_lt hx)]) fun x _ => ?_
  refine house_antidiagonal_sum_le hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((height_bound_scaled_monomial.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (house_integer_mul_le _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_nonneg_2 _) hP.nonneg_of_invariant_approximation)

theorem integral_polynomial_height_bound_1.derivative_coeff_bound {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_bound_scaled_monomial : bidegree_le A T P) (hP
    : integral_polynomial_height_bound_1 P B) :
    integral_polynomial_height_bound_1 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [projective_coefficient, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (house_mul_nat_cast_le _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.nonneg_of_invariant_approximation)
  · simp [coeff_eq_zero_of_natDegree_lt (height_bound_scaled_monomial.1.trans_lt hi), house_zero,
      mul_nonneg (Nat.cast_nonneg A) hP.nonneg_of_invariant_approximation]

theorem integral_polynomial_height_bound_1.house_transform_le {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (height_bound_scaled_monomial : bidegree_le A T P)
    (hP : integral_polynomial_height_bound_1 P B) :
    integral_polynomial_height_bound_1 (house_transform_le P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [projective_coefficient, coeff_derivation, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (house_mul_nat_cast_le _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.nonneg_of_invariant_approximation)
  · simp [coeff_eq_zero_of_natDegree_lt ((height_bound_scaled_monomial.2 i).trans_lt hj), house_zero,
      mul_nonneg (Nat.cast_nonneg T) hP.nonneg_of_invariant_approximation]

private theorem indexed_polynomial_height_bound (e : ℕ × ℕ) :
    integral_polynomial_height_bound_1 (indexed_bivariate_polynomial e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [projective_coeff_monomial]
  split_ifs <;> simp [house_one, house_zero]

private theorem integral_height_of_log_bound {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : WeightedHomogeneousMonic a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    integral_polynomial_height_bound_1 (specialize_coefficients_2 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [bivariate_coeff_eq_support_sum, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (support_degree_of_weighted_monic hG hm.1).2
    have h' := (support_degree_of_weighted_monic hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (house_sum_le_card_mul _ _ fun m _ => le_exp_of_log_max_le (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem quadratic_degree_product_le {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem linear_degree_product_le {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def degree_cutoff_2 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem weighted_monic_height_estimate :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition → (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((bivariate_transform_coeff_matrix a N (specialize_coefficients_2 rational_matrix_algebra_extension_condition) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (degree_cutoff_2 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((polynomial_coefficient_matrix a N (specialize_coefficients_2 rational_matrix_algebra_extension_condition) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (degree_cutoff_2 a N)) := by
  intro a N F _ _ rational_matrix_algebra_extension_condition Λ hΛ hG h_loc_16179
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (degree_cutoff_2 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [degree_cutoff_2, n, m]
  have exh_100 : ∀ x : 𝓞 F, house (x : F) ≤ degree_cutoff_2 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (degree_cutoff_2 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ degree_cutoff_2 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [degree_cutoff_2])
    refine log_max_house_le (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have height_bound_scaled_monomial := bidegree_of_weighted_monic hG
  have hne_106 := integral_height_of_log_bound hG h_loc_16179
  have hg := hne_106.derivative_coeff_bound height_bound_scaled_monomial
  have ht := hne_106.house_transform_le height_bound_scaled_monomial
  have h_loc_5356 := height_bound_scaled_monomial.derivative_coeff_bound
  have h_loc_22526 := height_bound_scaled_monomial.house_transform_le
  have hk : ∀ k, bidegree_le N (a * N) (indexed_bivariate_polynomial (exponent_of_fin (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (indexed_bivariate_degree_condition _).mono ((exponent_of_fin_bounds k).1.trans (Nat.sub_le _ _))
      (exponent_of_fin_bounds k).2
  have hu := fun k => indexed_polynomial_height_bound (F := F) (exponent_of_fin (N - 1) (a * N) k)
  have coefficient_linear_map_3 : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      integral_polynomial_height_bound_1 P ((n + 1) * (m + 1) * (c * E)) →
      integral_polynomial_height_bound_1 P (degree_cutoff_2 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ linear_degree_product_le hn hm hc hE)
  refine ⟨fun o c => exh_100 _ ?_, fun o c => exh_100 _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [bivariate_transform_coeff_matrix, Fin.addCases_left, bivariate_polynomial_transform_6, jacobian_corrected_partial_derivation]
      have h_le_4667 := (hg.mul h_loc_5356 ((hu c).house_transform_le (hk c))).fg_adjoin_and_is_transcendence_basis
        (ht.mul h_loc_22526 ((hu c).derivative_coeff_bound (hk c)))
      have h_le_5167 := (hg.mul h_loc_5356 (hg.house_transform_le h_loc_5356)).fg_adjoin_and_is_transcendence_basis (ht.mul h_loc_22526 (hg.derivative_coeff_bound h_loc_5356))
      refine ((hg.mul h_loc_5356 h_le_4667).fg_adjoin_and_is_transcendence_basis ((hu c).mul (hk c) h_le_5167)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (quadratic_degree_product_le hn hm E)
    | right c =>
      simp only [bivariate_transform_coeff_matrix, Fin.addCases_right]
      exact coefficient_linear_map_3 (c := 1) (by linarith)
        ((hne_106.mul height_bound_scaled_monomial (indexed_polynomial_height_bound _)).exi_106.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [polynomial_coefficient_matrix, Fin.addCases_left]
      exact coefficient_linear_map_3 (c := 1) (by linarith) (((hu c).mul (hk c) hne_106).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [polynomial_coefficient_matrix, Fin.addCases_right]
      exact coefficient_linear_map_3 (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end ExplicitBounds_1.Curves_1
