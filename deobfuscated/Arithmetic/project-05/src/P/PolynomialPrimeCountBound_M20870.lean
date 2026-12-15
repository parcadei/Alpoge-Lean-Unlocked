module
public import P.PrimePolynomialBoundOfAuxiliaryEstimat_M55174

@[expose] public section

namespace Corollaries_1

open Polynomial power_nonresonance Finset

open scoped Classical in
private lemma dyadic_count_le_interval_count (f : ℤ[X]) {M N : ℕ} (hMN : 2 * M ≤ N) :
    count_interval_polynomial_values f 2 M M ≤
      ((Finset.Icc 1 N).filter fun n : ℕ => integer_degree_condition_1 2 (f.eval (n : ℤ))).card := by
  unfold count_interval_polynomial_values
  refine card_le_card_of_injOn Int.toNat ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter, mem_Ioc] at hm
    rw [mem_coe, mem_filter, mem_Icc]
    have h0 : 0 ≤ m := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact hm.2
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Ioc] at ha hb
    omega

private lemma div_sixteen_mul_le {t c M N x : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hc : 1 / (2 * t) ≤ c) (hN : N ≤ 4 * M) (hx : c * M - M / (4 * t + 1) ≤ x) :
    N / (16 * t) ≤ x := by
  have h1 : M / (4 * t + 1) ≤ M / (4 * t) :=
    div_le_div_of_nonneg_left hM (by positivity) (by linarith)
  have h2 : 1 / (2 * t) * M ≤ c * M := mul_le_mul_of_nonneg_right hc hM
  have h3 : 1 / (2 * t) * M - M / (4 * t) = M / (4 * t) := by
    field_simp
    ring
  have h4 : N / (16 * t) ≤ M / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open scoped Classical in
theorem polynomial_prime_count_bound : prime_polynomial_value_bound := by
  intro K hI hD f hf H hH hfix N hN
  unfold prime_degree_height_bound at hN
  have hG : polynomial_count_bound K f.natDegree H 2 0
      (4 * 4 ^ (2 * polynomial_degree_height_bound f.natDegree H)) ≤ N / 2 := by
    have : polynomial_family_size_bound_1 K f.natDegree H 2 = polynomial_count_bound K f.natDegree H 2 0
        (4 * 4 ^ (2 * polynomial_degree_height_bound f.natDegree H)) := rfl
    omega
  have h_loc_18314 := hI f hf H hH 2 le_rfl 0 _ (N / 2) (N / 2) hG (by simp) le_rfl
  have hc := hD f hf H hH 2 le_rfl hfix
  have hle := dyadic_count_le_interval_count f (M := N / 2) (N := N) (by omega)
  have h4 : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  unfold polynomial_sieve_constant at hc
  unfold polynomial_prime_cutoff
  generalize N / 2 = M at h_loc_18314 hle h4
  generalize polynomial_degree_height_bound f.natDegree H = B at h_loc_18314 hc ⊢
  have hle' : (count_interval_polynomial_values f 2 M M : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n : ℕ => integer_degree_condition_1 2 (f.eval (n : ℤ))).card : ℝ) := by
    exact_mod_cast hle
  push_cast at h_loc_18314 ⊢
  have hx := (abs_le.mp h_loc_18314).1
  refine le_trans (div_sixteen_mul_le (t := (4 : ℝ) ^ (2 * B)) (M := (M : ℝ))
    (by positivity) (by positivity) hc h4 ?_) hle'
  linarith

end Corollaries_1
