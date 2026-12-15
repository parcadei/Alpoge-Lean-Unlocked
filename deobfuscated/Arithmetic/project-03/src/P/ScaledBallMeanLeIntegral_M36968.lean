module
public import P.FiniteDimensionalOfAlgebraicSubextensi_M48280

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1

namespace IntegralSpecialization

theorem prod_embeddings_eq_prod_roots {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [IsAlgClosed E] [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) (h : E → E) :
    ∏ σ : L →ₐ[F] E, h (σ pb.gen) = (((minpoly F pb.gen).aroots E).map h).prod := by
  classical
  have h_loc_15752 : ((minpoly F pb.gen).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have height_bound_prod : (((minpoly F pb.gen).aroots E).map h).prod = ∏ y ∈ ((minpoly F pb.gen).aroots E).toFinset, h y := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, h_loc_15752.dedup]
  rw [height_bound_prod, Finset.prod_subtype ((minpoly F pb.gen).aroots E).toFinset (p := fun y => y ∈ (minpoly F pb.gen).aroots E)
      (fun y => Multiset.mem_toFinset) h]
  exact Fintype.prod_equiv pb.liftEquiv' _ _ fun σ => rfl

theorem norm_derivative_eq_resultant {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    Algebra.norm F (Polynomial.aeval pb.gen (minpoly F pb.gen).derivative) =
      (minpoly F pb.gen).resultant (minpoly F pb.gen).derivative pb.dim (pb.dim - 1) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have h_monic_17 := (minpoly.monic pb.isIntegral_gen).map (algebraMap F E)
  have exists_weighted_homogeneous_monic_relation : ((minpoly F pb.gen).map (algebraMap F E)).natDegree = pb.dim := by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map, pb.natDegree_minpoly]
  have h_le_2070 : ((minpoly F pb.gen).map (algebraMap F E)).derivative.natDegree ≤ pb.dim - 1 := by
    rw [← exists_weighted_homogeneous_monic_relation]; exact Polynomial.natDegree_derivative_le _
  rw [Algebra.norm_eq_prod_embeddings F E, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← exists_weighted_homogeneous_monic_relation,
    Polynomial.resultant_eq_prod_eval _ _ _ (exists_weighted_homogeneous_monic_relation ▸ h_le_2070) (IsAlgClosed.splits _), h_monic_17.leadingCoeff, one_pow,
    one_mul, ← prod_embeddings_eq_prod_roots pb]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

end IntegralSpecialization

open IntegralSpecialization

variable {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion g w)

attribute [local instance] polynomial_algebra_structure rational_function_algebra_structure

def scaled_ball_mean_le_integral : MvPolynomial (Fin M.dim) ℤ :=
  M.minimal.resultant (Polynomial.derivative M.minimal) M.minimal.natDegree (M.minimal.natDegree - 1)

theorem polynomial_fraction_map : minpoly (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.generic_power_basis.gen =
    M.minimal.map ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))).comp
      (map (algebraMap ℤ ℚ))) := by
  rw [generic_power_basis_gen, minpoly.isIntegrallyClosed_eq_field_fractions' _ M.coordinate_integral_over_polynomial_ring, minpoly_integral_generator_eq,
    rational_coordinate_polynomial_1, Polynomial.map_map]

theorem discr_basis_eq : Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.generic_power_basis.basis =
    (-1) ^ (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
      (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2) *
      algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
        (map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral) := by
  rw [Algebra.discr_powerBasis_eq_norm, norm_derivative_eq_resultant, polynomial_fraction_map,
    Polynomial.derivative_map, Polynomial.resultant_map_map, power_basis_dim_eq_nat_degree]
  rfl

theorem aeval_ne_zero_of_invariant_specialization : M.scaled_ball_mean_le_integral ≠ 0 := by
  intro h
  have h1 := Algebra.discr_not_zero_of_basis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.generic_power_basis.basis
  rw [discr_basis_eq, h, map_zero, map_zero, mul_zero] at h1
  exact h1 rfl

theorem scaled_integral_mem_order {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral • x ∈ M.order := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (R := MvPolynomial (Fin M.dim) ℚ) (B := M.generic_power_basis) (by rw [generic_power_basis_gen]; exact M.coordinate_integral_over_polynomial_ring) hx
  rw [generic_power_basis_gen] at h
  set e := Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
    (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2
  have key : map (algebraMap ℤ ℚ) M.scaled_ball_mean_le_integral • x = ((-1) ^ e : MvPolynomial (Fin M.dim) ℚ) •
      (Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.generic_power_basis.basis • x) := by
    rw [discr_basis_eq]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ)
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w), map_mul, map_pow, map_neg, map_one]
    have h2 : ((-1 : gen w) ^ e) * ((-1) ^ e) = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  rw [key]
  exact Subalgebra.smul_mem _ h _

end ProjectiveImageCriterion
end w_arith.number_field_absolute_value_condition_33
