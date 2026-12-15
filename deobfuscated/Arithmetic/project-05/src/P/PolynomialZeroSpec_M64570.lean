module
public import P.TopDifferentialForm_M06618

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

namespace polynomial_zero_condition_2

theorem nat_degree_aeval_x_one_le_total_degree (p : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.aeval ![(Polynomial.X : ℚ[X]), 1] p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at exists_weighted_homogeneous_monic_relation
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

theorem homogenization_eq_sum (g : ℤ[X]) :
    MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (top_differential_form g) =
      MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C ((g.coeff i : ℤ) : ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i) := by
  simp [top_differential_form, map_sum, map_mul, map_pow, MvPolynomial.map_X, map_intCast]

theorem dehomogenize_top_differential_form (g : ℤ[X]) :
    MvPolynomial.aeval ![(Polynomial.X : ℚ[X]), 1] (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (top_differential_form g)) =
      g.map (Int.castRingHom ℚ) := by
  rw [homogenization_eq_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (g.map (Int.castRingHom ℚ)),
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  simp [map_sum, Polynomial.coeff_map]

theorem total_degree_top_differential_form_le (g : ℤ[X]) :
    (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (top_differential_form g)).totalDegree ≤ g.natDegree + 1 := by
  rw [homogenization_eq_sum]
  refine (MvPolynomial.IsHomogeneous.totalDegree_le (n := 1 + g.natDegree) ?_).trans (by omega)
  refine (MvPolynomial.isHomogeneous_X ℚ 1).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_)
  have hi' : i ≤ g.natDegree := by have := Finset.mem_range.mp hi; omega
  have h := ((MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) (g.natDegree - i))).C_mul ((g.coeff i : ℤ) : ℚ)
  rw [Nat.add_sub_cancel' hi'] at h
  simpa [mul_assoc] using h

end polynomial_zero_condition_2

open polynomial_zero_condition_2 in
theorem polynomial_zero_spec : polynomial_zero_condition_2 := by
  intro g hg hsep y ⟨z, hz⟩
  set Φ := MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (top_differential_form g) with hΦ
  set ψ := MvPolynomial.aeval (R := ℚ) ![(Polynomial.X : ℚ[X]), 1] with hψ
  have hf : ψ Φ = g.map (Int.castRingHom ℚ) := dehomogenize_top_differential_form g
  have h_loc_13924 : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have eq_zero_of_rat_mul_integral : g.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at h_loc_13924; omega
  have h_loc_3015 : Φ ≠ 0 := by intro h; rw [h, map_zero] at hf; exact eq_zero_of_rat_mul_integral hf.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hz; exact h_loc_3015 hz
  have h_loc_8439 : z ≠ 0 := by rintro rfl; simp at hz; exact h_loc_3015 hz
  have h_loc_2541 : ψ y * ψ y * ψ z = g.map (Int.castRingHom ℚ) := by rw [← hf, hz, map_mul, map_mul]
  have hunit : IsUnit (ψ y) := hsep.squarefree (ψ y) ⟨ψ z, h_loc_2541.symm⟩
  have hdy : (ψ y).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hn : g.natDegree ≤ z.totalDegree := by
    calc g.natDegree = (ψ y * ψ y * ψ z).natDegree := by rw [h_loc_2541, h_loc_13924]
      _ ≤ (ψ y * ψ y).natDegree + (ψ z).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (ψ y).natDegree + (ψ y).natDegree + (ψ z).natDegree := by
          gcongr; exact Polynomial.natDegree_mul_le
      _ ≤ z.totalDegree := by rw [hdy]; simpa using nat_degree_aeval_x_one_le_total_degree z
  have h_le_3987 : y.totalDegree + y.totalDegree + z.totalDegree ≤ g.natDegree + 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hy0 hy0,
      ← MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hy0 hy0) h_loc_8439, ← hz]
    exact total_degree_top_differential_form_le g
  have h_loc_18247 : y.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_loc_18247
  rw [h_loc_18247] at hy0 ⊢
  exact (isUnit_iff_ne_zero.mpr fun h => hy0 (by rw [h, map_zero])).map MvPolynomial.C

end w_arith.FinitePolynomialEstimates
