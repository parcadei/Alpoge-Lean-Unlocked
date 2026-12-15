module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.MapFieldElement_M13273
public import P.MatrixFactorZero_M50049
public import P.ExistsValuationComparisonFamily_M93186
public import P.ReduceLieEquation_M12329

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

theorem uniformization_valuation_coordinates (m r : ℕ) : siegel_uniformization_1 (fun ω (α : Fin (r + 1)) => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) := by
  have h := uniformization_of_basis_images (p := p) (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω (α : Fin (r + 1)) => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω := by
    funext ω l
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

theorem lifted_basis_of_is_unit_det {n : ℕ} {w : Matrix (Fin n) (Fin n) (witt_vector_ring p)} (h : IsUnit w.det) :
    IntegralDifferentialBasis w := by
  have e : (w.map (WittVector.constantCoeff : witt_vector_ring p →+* padic_matrix_set_transform p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : witt_vector_ring p →+* padic_matrix_set_transform p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem partial_scaling_diagonal (t : witt_vector_ring p) (j : ℕ) :
    witt_coefficient_matrix r t j = scalar_step_matrix r (1 : witt_vector_ring p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [witt_coefficient_matrix, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem lifted_basis_of_unit_scaling {t : witt_vector_ring p} (ht : IsUnit t) (j : ℕ) : IntegralDifferentialBasis (witt_coefficient_matrix r t j) := by
  refine lifted_basis_of_is_unit_det ?_
  rw [partial_scaling_diagonal, Matrix.det_mul, det_elementary_matrix_1, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem full_scaling_action {ξ : local_measure_index W (m + 1)} (hξ : local_index_and_sum_pullback S U lam m ξ) {t : witt_vector_ring p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) (witt_coefficient_matrix r t (r + 1)) a = ξ (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) (scalar_step_matrix r t) a := by
  have hw : witt_coefficient_matrix r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * scalar_step_matrix r t α l := by
    ext i l
    simp only [witt_coefficient_matrix, Matrix.of_apply, scalar_step_matrix, if_pos l.2, one_pow, mul_one]
    by_cases intermediate_valuation_condition_holds_2 : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' intermediate_valuation_condition_holds_2]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (uniformization_valuation_coordinates ι m r)
    (lifted_basis_of_is_unit_det (by rw [det_elementary_matrix_1]; exact isUnit_one)) fun α => ht.pow _

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
