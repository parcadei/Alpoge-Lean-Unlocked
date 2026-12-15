module

public import P.ExistsUniquePowerSeriesLift_M14884
public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.MemProductFiltrationIff_M78263
public import P.StepEqTopOfLeNegRadius_M14729

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants

variable {A : DenseRationalPlaceSystem} {k : ℕ}

private theorem taylor_coeff_eq_binomial_sum (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem auxiliary_polynomial_nat_degree_le (node : Fin k → ℤ) : (auxiliary_int_polynomial node).natDegree ≤ k := by
  unfold auxiliary_int_polynomial
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem basis_polynomial_degree_lt_dimension (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * auxiliary_int_polynomial node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := auxiliary_int_polynomial node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (auxiliary_int_polynomial node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (auxiliary_polynomial_nat_degree_le node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem taylor_row_mul_basis_eq_weighted_entry (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, exists_unique_power_series_lift (node v) (2 * R * k) m n * ternary_matrix_1 node R n p = WeightedColumnData node R (m', v) p := by
  simp only [exists_unique_power_series_lift, ternary_matrix_1, WeightedColumnData, Matrix.of_apply]
  rw [taylor_coeff_eq_binomial_sum (node v) _ (basis_polynomial_degree_lt_dimension node p), hm]

private theorem rational_matrix_mul_apply_eq_cast_sum {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (cast_int_matrix ℚ s * cast_int_matrix ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [cast_int_matrix, Matrix.mul_apply]

theorem degree_filtration_matrix_preimage (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (paired_block_subspace E.z R) = (E.map_111 (2 * R * k)).exi_108 (cast_int_matrix ℚ (ternary_matrix_1 node R)) := by
  ext x
  rw [pull, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_matrix_preimage_iff, mem_product_filtration_iff E node hg hR]
  simp only [paired_block_subspace, int_102.Sub.mem_weighted_product_iff, weighted_atlas_transform.mem_coordinate_product_iff, matrix_action_comp_1]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      arithmeticAction_1 A.M.W (cast_int_matrix ℚ (exists_unique_power_series_lift (node v) (2 * R * k)) * cast_int_matrix ℚ (ternary_matrix_1 node R)) x m =
        arithmeticAction_1 A.M.W (cast_int_matrix ℚ (WeightedColumnData node R)) x (m', v) := by
    intro v m m' hm
    rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rational_matrix_mul_apply_eq_cast_sum, taylor_row_mul_basis_eq_weighted_entry node v m m' hm p]
    simp [cast_int_matrix]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [PrimeLocalAnalysis.PolynomialGluing.step_eq_top_of_le_neg_radius (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5
