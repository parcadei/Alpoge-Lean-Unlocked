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

theorem transformed_monomial_span_eq (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : induced_adjoint_matrix g n = polynomial_data_coefficient_matrix (fun m : Mat_100 n => transformed_monomial g m.1) n := rfl

theorem eq_sum_coefficient_images (m : Mat_100 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem monomial_formula_reindex (m : Fin 3 → ℕ) : compare_compatible_matrix_images K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [compare_compatible_matrix_images, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem is_homogeneous_map_coeff_linear (l : Fin 3 → K) : (polynomial_expression_bound_map_of_monomials l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem homogeneous_linear_form_pow (l : Fin 3 → K) (j : ℕ) : (polynomial_expression_bound_map_of_monomials l ^ j).IsHomogeneous j := by simpa using (is_homogeneous_map_coeff_linear l).pow j

theorem transformed_monomial_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : Mat_100 n) : (transformed_monomial g m.1).IsHomogeneous n := by
  simpa [transformed_monomial, Fin.sum_univ_three, eq_sum_coefficient_images m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => homogeneous_linear_form_pow (g r) (m.1 r)

private def adjoint_monomial_2 (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : Mat_100 n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem polynomial_coefficient_expansion {F : polynomial_data_over_field K} (hF : F.IsHomogeneous n) :
    F = ∑ m : Mat_100 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • compare_compatible_matrix_images K m.1 := by
  ext d
  simp only [monomial_formula_reindex, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (adjoint_monomial_2 d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [adjoint_monomial_2, ← h]))]
    simp [adjoint_monomial_2]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem sum_coeff_eq_functional (T : polynomial_data_over_field K →ₗ[K] K) {F : polynomial_data_over_field K} (hF : F.IsHomogeneous n) :
    ∑ m : Mat_100 n, T (compare_compatible_matrix_images K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [polynomial_coefficient_expansion hF]
  simp [map_sum, mul_comm]

theorem aeval_monomial_eq_prod {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (compare_compatible_matrix_images K m) = ∏ r, f r ^ m r := by simp [compare_compatible_matrix_images, map_prod, _root_.map_pow]

theorem linear_form_matrix_action (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => polynomial_expression_bound_map_of_monomials (γ r)) (polynomial_expression_bound_map_of_monomials l) = polynomial_expression_bound_map_of_monomials (Matrix.vecMul l γ) := by
  simp [polynomial_expression_bound_map_of_monomials, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem transformed_monomial_mul (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => polynomial_expression_bound_map_of_monomials (γ r)) (transformed_monomial g a) = transformed_monomial (g * γ) a := by
  simp only [transformed_monomial, map_prod, _root_.map_pow, linear_form_matrix_action]; rfl

theorem induced_adjoint_matrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : induced_adjoint_matrix (g * γ) n = induced_adjoint_matrix γ n * induced_adjoint_matrix g n := by
  ext m m'
  rw [Matrix.mul_apply, transformed_monomial_span_eq, polynomial_data_coefficient_matrix, ← transformed_monomial_mul, polynomial_coefficient_expansion (transformed_monomial_homogeneous g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, aeval_monomial_eq_prod, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem induced_adjoint_matrix_one (n : ℕ) : induced_adjoint_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [transformed_monomial_span_eq, polynomial_data_coefficient_matrix, show transformed_monomial 1 m'.1 = compare_compatible_matrix_images K m'.1 by simp [transformed_monomial, compare_compatible_matrix_images, polynomial_expression_bound_map_of_monomials, Matrix.one_apply],
    monomial_formula_reindex, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem adjoint_map_bot {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    exi_108 (induced_adjoint_matrix g n) (⊥ : M.Sub (Mat_100 n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : arithmeticAction_1 M.W (induced_adjoint_matrix g⁻¹ n) (arithmeticAction_1 M.W (induced_adjoint_matrix g n) y) = y := by
    rw [matrix_action_comp_1, ← induced_adjoint_matrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), induced_adjoint_matrix_one, arithmetic_action_one_eq_id]; rfl
  simpa [show arithmeticAction_1 M.W (induced_adjoint_matrix g n) y = 0 from hy] using h.symm

theorem sum_rational_adjoint_span (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : Mat_100 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := eq_sum_coefficient_images m
    simp
    omega
  · have := eq_sum_coefficient_images m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem card_rational_adjoint_span (n : ℕ) : (Fintype.card (Mat_100 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using sum_rational_adjoint_span (fun _ => (1 : ℝ)) n

theorem adjoint_subspace_formula {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R)
    (hn : 2 * R ≤ n + 1) :
    eta_100 (⊤ : M.Sub (Mat_100 n)) - eta_100 (rational_adjoint_subspace g z R n) = (n + 1) * exists_separating_dot_product z R - sum_prod_dot_product z R := by
  rw [show rational_adjoint_subspace g z R n = (deriv_eq_sum_of_weighted_sum fun m : Mat_100 n => z.step (R - m.1 0)).map (induced_adjoint_matrix g n) from rfl,
    PolynomialMatrixAction.subspace_bound_of_trivial_kernel (adjoint_map_bot hg n), rank_direct_sum_eq_sum, rank_top_eq_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    sum_rational_adjoint_span (fun j => M.paired_integrals_eq_diagonal - eta_100 (z.step (R - j))) n]
  exact_mod_cast frame_bound_of_auxiliary_bounds hz (q := n + 1) hn

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
