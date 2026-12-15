module
public import P.FramedConeData_M42305
public import P.SquareZeroLiftAlgebraMap_M35192

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Complex w_arith.AnalyticHypotheses

variable {g : ℕ}

def relative_polynomial_subalgebra (g M : ℕ) : Subalgebra ℚ (relative_polynomial g) :=
  (rational_polynomial_subalgebra g M).map (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g))

def level_function_field (g M : ℕ) : Subfield (relative_polynomial g) :=
  Subfield.closure (relative_polynomial_subalgebra g M : Set (relative_polynomial g))

def polynomial_index_of_multiplicities (M : ℕ) (n : (Der_100 g 2 → Der_100 g M) → ℤ) : polynomial_index_space_1 g :=
  ∑ σ, (n σ : polynomial_index_space_1 g) * (rank_reindex_matrix M σ).1

def grid_polynomial (t : polynomial_grid g) : relative_polynomial g :=
  if t = none then
    algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
      (algebraMap ℂ (polynomial_index_space_1 g) ((2 * Real.pi * I) ^ Fintype.card (upper_triangular_indices g))⁻¹ * distinguished_polynomial_index g ^ (2 * g + 3))
  else 1

def relative_derivation (t : polynomial_grid g) : Derivation ℚ (relative_polynomial g) (relative_polynomial g) :=
  grid_polynomial t •
    Derivation.extend_derivation_1 (K := relative_polynomial g)
      ((holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (polynomial_index_space_1 g) (polynomial_index_space_1 g))

theorem combine_indices_algebra_map (F : polynomial_grid g → polynomial_index_space_1 g) :
    (Matrix.of fun a j : polynomial_grid g => relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F j))).det =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (combine_polynomial_indices F) := by
  have hentry : ∀ a j, relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F j)) =
      grid_polynomial a * algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
        (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [relative_derivation, Derivation.smul_apply, smul_eq_mul, Derivation.square_zero_lift_algebra_map]
    rfl
  have h_loc_21243 : (Matrix.of fun a j : polynomial_grid g =>
      relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F j))) =
      Matrix.of fun a j => grid_polynomial a *
        Matrix.transpose ((Matrix.of fun s t : polynomial_grid g =>
          holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (F s)).map (algebraMap (polynomial_index_space_1 g) (relative_polynomial g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [h_loc_21243, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [grid_polynomial, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [combine_polynomial_indices, Algebra.smul_def, ← mul_assoc, holomorphic_subalgebra.complement_jacobian, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem multiplicity_polynomial_mem_subalgebra (M : ℕ) (n : (Der_100 g 2 → Der_100 g M) → ℤ) :
    polynomial_index_of_multiplicities M n ∈ rational_polynomial_subalgebra g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (rank_reindex_matrix M σ).2

theorem relative_subalgebra_subset (g M : ℕ) :
    (relative_polynomial_subalgebra g M : Set (relative_polynomial g)) ⊆ level_function_field g M :=
  Subfield.subset_closure

end w_arith.AbelianHeights_1
