module
public import P.SmallPolynomialMatrixLift_M96245

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def graded_component_map (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_homogeneous_component (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (graded_component_map m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [graded_component_map, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [graded_component_map, hm]

private theorem homogeneous_component_mul_left_1 {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    graded_component_map (n + m) (f * q) = f * graded_component_map m q := by
  classical
  ext e
  rw [coeff_homogeneous_component, coeff_mul, coeff_mul]
  simp only [coeff_homogeneous_component]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

private theorem graded_component_apply {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    scaled_polynomial_vector t d v l = graded_component_map (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [scaled_polynomial_vector, graded_component_map, h]

private theorem mul_vec_homogeneous_component {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : matrix_weighted_homogeneous_condition ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ scaled_polynomial_vector tb d v = fun k => graded_component_map (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, graded_component_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, homogeneous_component_mul_left_1 hh]

theorem polynomial_factorization_condition_3 : scaled_polynomial_vector_mem_kernel := by
  intro c B μ κ _ _ ta tb D hD v wed_100 d
  rw [mul_vec_homogeneous_component hD, wed_100]
  funext k
  simp

end w_arith.AbelianHeights_1.ExplicitInequalities_1
