module
public import P.PolynomialSolutionSizeLeIterate_M89147
public import P.UniformBasisBound_M84485
public import P.SectionEvaluationFamily_M31654

@[expose] public section

noncomputable section

open NumberField Polynomial
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G)
  {i b : ℕ}
include hG

theorem PlaneFunctionFieldPresentation.filtration_size_le_iterate {x y : K} {E N : F[X][Y]} (h : PlaneFunctionFieldPresentation x y E)
    (hE : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : algebraic_approximation_bound F J x y (G^[i] b) (aevalAeval x y N)) :
    (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := hu
  have := h.finite_dimensional_of_algebraic_subextension
  have h_loc_3361 : E.natDegree ≤ G^[i] b := (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hE
  have h_loc_10099 : Q.natDegree ≤ G^[i] b := (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hQ
  obtain ⟨u, v, -, -, huv, -, wed_100⟩ := (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.exists_polynomials_of_degree_lt hG hE hQ h_loc_3361 h_loc_10099 le_rfl le_rfl
    (Or.inl h.nat_degree_pos_of_irreducible_dvd_monic.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.resultant_eq_algebra_norm Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact h_ne_zero_368 hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.eq_zero_of_degree_lt_and_eval_zero ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have h_loc_1940 := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have orbit_height := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, h_loc_1940, zero_mul, add_zero, zero_add] at hB orbit_height ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - orbit_height
  have h_mem_1051 : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (P * v) ≤ G^[i + 10] b :=
    (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up hP (by omega)) wed_100
  have orbit_height : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG h_mem_1051 (hG.up hE (by omega))
  have hres : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size_resultant_le_iterate hG hE hQ h_loc_3361 h_loc_10099
  have h_loc_16179 : ∀ j, (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG orbit_height j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact polynomial_solution_size_le_iterate hG hr0 hj hc (hG.up hres (by omega))
  have h_loc_1758 : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans h_loc_3361) (by omega)
  exact hG.up ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size_le_of_degree_coeff_le hG h_loc_1758 h_loc_16179) (by omega)

end w_arith.scalar_extension_condition_1
