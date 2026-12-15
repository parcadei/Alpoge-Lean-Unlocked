module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

namespace finite_index_condition_10

variable {d : ℕ}

theorem integer_vector_weight_nonneg (x : Fin d → ℤ) : 0 ≤ integer_vector_weight_1 x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem integer_vector_weight_dvd_entry (x : Fin d → ℤ) (i : Fin d) : integer_vector_weight_1 x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem vector_weight_eq_zero_iff (x : Fin d → ℤ) : integer_vector_weight_1 x = 0 ↔ x = 0 := by
  unfold integer_vector_weight_1
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem vector_eq_weight_smul_transform (x : Fin d → ℤ) : x = integer_vector_weight_1 x • integer_vector_transform x := by
  funext i
  simp only [integer_vector_transform, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (integer_vector_weight_dvd_entry x i)).symm

theorem primitive_vector_weight_eq_one {x : Fin d → ℤ} (hx : x ≠ 0) : integer_vector_weight_1 (integer_vector_transform x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem vector_weight_neg (x : Fin d → ℤ) : integer_vector_weight_1 (-x) = integer_vector_weight_1 x := by
  apply Int.dvd_antisymm (integer_vector_weight_nonneg _) (integer_vector_weight_nonneg _)
  · exact Finset.dvd_gcd fun i _ => by simpa using integer_vector_weight_dvd_entry (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (integer_vector_weight_dvd_entry x i).neg_right

theorem primitive_vector_neg (x : Fin d → ℤ) : integer_vector_transform (-x) = -integer_vector_transform x := by
  funext i
  simp only [integer_vector_transform, vector_weight_neg, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (integer_vector_weight_dvd_entry x i)

theorem dot_product_eq_weight_mul (x y : Fin d → ℤ) : x ⬝ᵥ y = integer_vector_weight_1 x * (integer_vector_transform x ⬝ᵥ y) := by
  conv_lhs => rw [vector_eq_weight_smul_transform x]
  rw [smul_dotProduct, smul_eq_mul]

theorem vector_size_nonneg_2 (x : Fin d → ℤ) : 0 ≤ complex_family_size x := by
  unfold complex_family_size dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem vector_size_eq_weight_sq_mul (x : Fin d → ℤ) : complex_family_size x = integer_vector_weight_1 x ^ 2 * complex_family_size (integer_vector_transform x) := by
  unfold complex_family_size
  conv_lhs => rw [vector_eq_weight_smul_transform x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end finite_index_condition_10

open finite_index_condition_10 in
theorem finite_index_theorem : finite_index_condition_10 := by
  intro d x y
  refine ⟨integer_vector_weight_nonneg x, integer_vector_weight_dvd_entry x, fun hx => ⟨?_, primitive_vector_weight_eq_one hx⟩,
    vector_eq_weight_smul_transform x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (integer_vector_weight_nonneg x) fun h => hx ((vector_weight_eq_zero_iff x).1 h.symm)
  · rw [primitive_vector_neg]
    simp [complex_family_size]
  · rw [dot_product_eq_weight_mul, mul_eq_zero, vector_weight_eq_zero_iff, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : integer_vector_transform x = 0 := by
        funext i
        simp [integer_vector_transform, hx]
      rw [h0, hx]
    · have hg : 1 ≤ integer_vector_weight_1 x := lt_of_le_of_ne (integer_vector_weight_nonneg x)
        (fun h => hx ((vector_weight_eq_zero_iff x).1 h.symm))
      rw [vector_size_eq_weight_sq_mul x]
      have hp := vector_size_nonneg_2 (integer_vector_transform x)
      have : 1 ≤ integer_vector_weight_1 x ^ 2 := one_le_pow₀ hg
      nlinarith

end w_arith.PolynomialMeasure_10.admissible_support_index
