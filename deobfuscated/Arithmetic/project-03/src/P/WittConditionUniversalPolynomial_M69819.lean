module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem mem_weight_filtration_of_witt {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : Pol_101 K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (witt_coefficient_filtration p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := (MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h) a ha
  rw [MultivariatePolynomial_2.weight_int_cast (w := weighted_monomial_index p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (weighted_monomial_index p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := by funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem witt_condition_universal_polynomial {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) K n Finset.univ) 1 i (exists_universal_support_polynomial p (fun _ : ι => n) K l) := by
  have h := witt_coeff_universal_support (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem coeff_mem_weight_filtration_3 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((exists_universal_support_polynomial p (fun _ : ι => n) K l) ^ e * exists_universal_support_polynomial p (fun _ : ι => n) K l').coeff i ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((witt_condition_universal_polynomial (K := K) (p := p) n l i).pow e).mul (witt_condition_universal_polynomial (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert mem_weight_filtration_of_witt hx using 2
  push_cast; ring

theorem product_coeff_weight_bound {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (exists_universal_support_polynomial p (fun _ : ι => n) K l₀ - (exists_universal_support_polynomial p (fun _ : ι => n) K l) ^ e * exists_universal_support_polynomial p (fun _ : ι => n) K l').coeff i ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((witt_condition_universal_polynomial (K := K) (p := p) n l i).pow e).mul (witt_condition_universal_polynomial (K := K) (p := p) n l' i)
  have h0 := (witt_condition_universal_polynomial (K := K) (p := p) n l₀ i).mono (MultivariatePolynomial_2.monotone_weight_filtration _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.exi_106) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert mem_weight_filtration_of_witt hx using 2
  push_cast; ring

theorem mem_filtration_of_monomial_mul {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : Mat_100 dep} {Q : Pol_101 K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ weight_filtration_1 p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ := by
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := mem_iff_support_weight_le.1 h _ hab
  rw [support_partial_degree_add (p := p)] at h1
  linarith [degree_nonneg_of_effective (p := p) hω a]

end w_arith.Roth_1
