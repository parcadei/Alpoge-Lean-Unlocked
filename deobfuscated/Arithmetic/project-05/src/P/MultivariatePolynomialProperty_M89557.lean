module
public import P.IdealHeightCondition_M68782

public section

noncomputable section

namespace Corollaries_1

open Finset Filter Topology

variable {n : ℕ}

private lemma card_integer_box_1 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma polynomial_count_le_box (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    polynomial_level_complexity F q ≤ q ^ n := by
  unfold polynomial_level_complexity
  rw [← card_integer_box_1 q]
  exact card_filter_le _ _

private lemma local_polynomial_factor_le_one (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    polynomial_prime_weight F k p ≤ 1 := by
  unfold polynomial_prime_weight
  have : 0 ≤ (polynomial_level_complexity F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma local_density_nonneg (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ polynomial_prime_weight F k p := by
  unfold polynomial_prime_weight
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (polynomial_level_complexity F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := polynomial_count_le_box F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma poly_growth_bound_nonneg (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ poly_growth_bound F k z :=
  prod_nonneg fun _ hp => local_density_nonneg F k (mem_filter.1 hp).2

private lemma poly_growth_bound_succ_le (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    poly_growth_bound F k (z + 1) ≤ poly_growth_bound F k z := by
  unfold poly_growth_bound
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (poly_growth_bound_nonneg F k z)
      (local_polynomial_factor_le_one F k _)
  · exact le_rfl

theorem multivariate_polynomial_property_2 : polynomial_density_euler_product_tendsto := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (poly_growth_bound_succ_le F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact poly_growth_bound_nonneg F k z⟩

end Corollaries_1
