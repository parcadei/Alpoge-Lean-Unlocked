import P.AffineRelationSystem_M41489
import P.HomogeneousEliminationData_M87227
import P.AlgebraicIndependentOfAdjoinEqTop_M40961

set_option autoImplicit false
noncomputable section
namespace ValuedPolynomialAlgebra.ProjectivePolynomial
end ValuedPolynomialAlgebra.ProjectivePolynomial
namespace AlgebraicCoordinates.ProjectivePolynomial
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.ProjectivePolynomial
variable [lie_coordinate_transform]
open MvPolynomial AlgebraicCoordinates.M
open ValuedFieldExtensions_3 (OrthogonalTripotentDecomposition)
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : dehomogenization_coeff_spec_1) (σ : HomogeneousMonomialCircuit M κ δ) (b : Fin σ.s → K)

theorem homogeneous_det_map (P : OrthogonalTripotentDecomposition (κ + 1) K) : is_homogeneous_det_1 (map (algebraMap K L) P) = map (algebraMap K L) (is_homogeneous_det_1 P) := by
  rw [is_homogeneous_det_1, is_homogeneous_det_1, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem map_block_diagonal_product (P : OrthogonalTripotentDecomposition (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [HomogeneousMonomialCircuit.π, HomogeneousMonomialCircuit.π, weighted_derivative_sequence, weighted_derivative_sequence, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem exists_valuation_comparison_family {N d : ℕ} (u : determinant_product_equations N d → Fin σ.s) : exists_homogeneous_of_bounded_polynomial ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (exists_homogeneous_of_bounded_polynomial (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem variable_pow_eq_sum_iff_map {P : OrthogonalTripotentDecomposition M K} {Q} (e : Q = map (algebraMap K L) P) : σ.point_lies_in_open (algebraMap K L ∘ b) Q ↔ σ.point_lies_in_open b P := by
  simp only [e, HomogeneousMonomialCircuit.point_lies_in_open, exists_valuation_comparison_family fr, homogeneous_det_map, ← map_bind₁, eval_eq_zero_iff_dvd]
theorem bind_map_algebra_map (P : OrthogonalTripotentDecomposition M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => exists_valuation_comparison_family fr σ b _)
theorem bounded_polynomial_field_transfer (h : σ.IrreducibleChartCriterion (algebraMap K L ∘ b)) : σ.IrreducibleChartCriterion b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  minimal_relation_of_independent_eval := (exists_valuation_center_2 (L := L) (by rw [← homogeneous_det_map, ← exists_valuation_comparison_family fr]; exact h.minimal_relation_of_independent_eval)).irreducible
  del := (variable_pow_eq_sum_iff_map fr σ b (map_X _ _).symm).not.1 h.del
  scalar_tower_polynomial_comparison j := eval_eq_zero_iff_dvd (L := L).1 (by simpa only [map_sub, map_mul, map_X, exists_valuation_comparison_family fr, homogeneous_det_map] using h.scalar_tower_polynomial_comparison j)
  on := (variable_pow_eq_sum_iff_map fr σ b (by rw [← bind_map_algebra_map fr, ← map_block_diagonal_product, ← exists_valuation_comparison_family fr])).1 h.on
  eq i := (variable_pow_eq_sum_iff_map fr σ b (by rw [← bind_map_algebra_map fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← map_block_diagonal_product, ← map_block_diagonal_product, ← exists_valuation_comparison_family fr, ← exists_valuation_comparison_family fr])).1 (h.eq i)
  off := (variable_pow_eq_sum_iff_map fr σ b (by rw [← bind_map_algebra_map fr, map_mul (map _), map_X, ← map_block_diagonal_product, ← exists_valuation_comparison_family fr])).not.1 h.off
  polynomial_condition_of_trace i := (variable_pow_eq_sum_iff_map fr σ b (by simp only [HomogeneousMonomialCircuit.ind_102, HomogeneousMonomialCircuit.F, map_sub, map_pow, map_sum, map_mul, map_X, exists_valuation_comparison_family fr])).1 (h.polynomial_condition_of_trace i)
theorem exists_iterate_stable_prime_subset : intermediate_field_polynomial_condition_15 := fun M κ δ σ Ω _ _ β norm_bound_operator_action => by
  have h := bounded_polynomial_field_transfer fr σ β (norm_bound_operator_action (AlgebraicClosure Ω))
  have p := h.minimal_relation_of_independent_eval.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (zero_free_polydisc_iff_ring_bifiltration (is_homogeneous_det_1 (σ.H β)) fun i => is_homogeneous_det_1 (σ.A β i)), ⟨fun _ => hom, fun _ _ => mem_ker_iff_dvd_bind⟩, fun L _ _ => ?_,
    bound_of_valuation_tests p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.scalar_tower_polynomial_comparison,
    fun P => exists_map_of_embedding_families p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (mem_ker_iff_dvd_bind ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.polynomial_condition_of_trace i)⟩
  · rw [action_condition_map, ← homogeneous_det_map, ← exists_valuation_comparison_family fr]
    refine pol_102 (bounded_polynomial_field_transfer (L := AlgebraicClosure L) fr σ _ ?_).minimal_relation_of_independent_eval.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact norm_bound_operator_action _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [HomogeneousMonomialCircuit.point_lies_in_open, bind₁_X_right]

end AlgebraicCoordinates.ProjectivePolynomial
