module

public import P.StepEqTopOfLeNegRadius_M14729
public import P.SubspaceBoundOfTrivialKernel_M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {n : ℕ}

abbrev polynomial_data_over_field (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def polynomial_expression_bound_map_of_monomials (l : Fin 3 → K) : polynomial_data_over_field K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def transformed_monomial (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : polynomial_data_over_field K := ∏ r, polynomial_expression_bound_map_of_monomials (g r) ^ m r
def compare_compatible_matrix_images (K : Type) [Field K] (m : Fin 3 → ℕ) : polynomial_data_over_field K := ∏ r, MvPolynomial.X r ^ m r
def polynomial_data_coefficient_matrix {ι : Type} (f : ι → polynomial_data_over_field K) (n : ℕ) : Matrix (Mat_100 n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem transformed_monomial_span_eq (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : induced_adjoint_matrix g n = polynomial_data_coefficient_matrix (fun m : Mat_100 n => transformed_monomial g m.1) n :=
  rfl

theorem eq_sum_coefficient_images (m : Mat_100 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem monomial_formula_reindex (m : Fin 3 → ℕ) : compare_compatible_matrix_images K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [compare_compatible_matrix_images]

theorem is_homogeneous_map_coeff_linear (l : Fin 3 → K) : (polynomial_expression_bound_map_of_monomials l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem homogeneous_linear_form_pow (l : Fin 3 → K) (j : ℕ) : (polynomial_expression_bound_map_of_monomials l ^ j).IsHomogeneous j := by
  simpa using (is_homogeneous_map_coeff_linear l).pow j

theorem transformed_monomial_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : Mat_100 n) : (transformed_monomial g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => polynomial_expression_bound_map_of_monomials (g r) ^ m.1 r) m.1
    fun r _ => homogeneous_linear_form_pow (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem polynomial_coefficient_expansion {F : polynomial_data_over_field K} (hF : F.IsHomogeneous n) :
    F = ∑ m : Mat_100 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • compare_compatible_matrix_images K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, monomial_formula_reindex, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : Mat_100 n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem sum_coeff_eq_functional (T : polynomial_data_over_field K →ₗ[K] K) {F : polynomial_data_over_field K} (hF : F.IsHomogeneous n) :
    ∑ m : Mat_100 n, T (compare_compatible_matrix_images K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [polynomial_coefficient_expansion hF]
  simp [mul_comm]

theorem aeval_monomial_eq_prod {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (compare_compatible_matrix_images K m) = ∏ r, f r ^ m r := by
  simp [compare_compatible_matrix_images]

theorem linear_form_matrix_action (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => polynomial_expression_bound_map_of_monomials (γ r)) (polynomial_expression_bound_map_of_monomials l) = polynomial_expression_bound_map_of_monomials (Matrix.vecMul l γ) := by
  simp only [polynomial_expression_bound_map_of_monomials, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem induced_adjoint_matrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : induced_adjoint_matrix (g * γ) n = induced_adjoint_matrix γ n * induced_adjoint_matrix g n := by
  ext m m'
  have h := sum_coeff_eq_functional ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => polynomial_expression_bound_map_of_monomials (γ r)).toLinearMap) (transformed_monomial_homogeneous g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_monomial_eq_prod, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [transformed_monomial, map_prod, _root_.map_pow, linear_form_matrix_action]
  rfl

theorem induced_adjoint_matrix_one (n : ℕ) : induced_adjoint_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : transformed_monomial (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = compare_compatible_matrix_images K m'.1 := by
    simp [transformed_monomial, compare_compatible_matrix_images, polynomial_expression_bound_map_of_monomials, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [transformed_monomial_span_eq, polynomial_data_coefficient_matrix, this, monomial_formula_reindex, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem adjoint_map_bot {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    exi_108 (induced_adjoint_matrix g n) (⊥ : M.Sub (Mat_100 n)) = ⊥ :=
  map_bot_of_left_inverse (s := induced_adjoint_matrix g⁻¹ n) (by rw [← induced_adjoint_matrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, induced_adjoint_matrix_one])

theorem sum_rational_adjoint_span (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : Mat_100 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := eq_sum_coefficient_images m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := eq_sum_coefficient_images m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_rational_adjoint_span (n : ℕ) : (Fintype.card (Mat_100 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sum_rational_adjoint_span (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, sum_range_cast_eq_choose_two]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem adjoint_subspace_formula {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R)
    (hn : 2 * R ≤ n + 1) :
    eta_100 (⊤ : M.Sub (Mat_100 n)) - eta_100 (rational_adjoint_subspace g z R n) = (n + 1) * exists_separating_dot_product z R - sum_prod_dot_product z R := by
  have h := frame_bound_of_auxiliary_bounds hz hn
  rw [← sum_rational_adjoint_span fun j => M.paired_integrals_eq_diagonal - eta_100 (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [rational_adjoint_subspace, PolynomialMatrixAction.subspace_bound_of_trivial_kernel (adjoint_map_bot hg n), rank_direct_sum_eq_sum, rank_top_eq_card]
  simpa using h

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
