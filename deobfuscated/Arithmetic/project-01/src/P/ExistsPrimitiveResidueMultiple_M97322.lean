import P.ValuationRingCoordinates_M94111
import P.CoreOfAnalyticExtensions_M15488
import P.RationalAndLocalMatrixData_M61245

set_option autoImplicit false
noncomputable section
namespace Ana_100.P
open MvPolynomial ValuedFieldExtensions_6 DynamicalSetting_1 Ana_100.W
def DifferentialWeierstrassCoordinates (P : ∀ {N d : ℕ}, ProjectiveEndomorphismData ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : BoundedLatticePairs, W.V → Prop) : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y W O a b x, 2 ≤ d → ProperIntegralVariety Y → dim Y ≤ N →
  A.lattice_pair_condition f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def polynomial_relation_condition_58 : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y W O a b x, 2 ≤ d → ProperIntegralVariety Y → A.lattice_pair_condition f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.projective_subset_condition Y
def polynomial_degree_condition_121 : Prop := DifferentialWeierstrassCoordinates fun f _ W _ => f.valuation_ring_coordinates → scale_step_condition (⊥ : W.F) ⊤
def polynomial_evaluation_condition_48 : Prop := DifferentialWeierstrassCoordinates fun f _ W _ => f.projective_endomorphism_condition → valuation_subring_index_condition (⊥ : W.F) ⊤
def polynomial_specialization_condition_84 : Prop := DifferentialWeierstrassCoordinates fun _ _ W O => ¬ IsSaturated_1 O (⊥ : W.F) ⊤
def eventually_exists_automorphic_matrix : Prop := ∀ (A : Ana_100.A.ConjugateIntegralOrder) N d (f : ProjectiveEndomorphismData ℂ N d) Y, 2 ≤ d → ProperIntegralVariety Y → point_set_relation f.card_le_degree_pow Y → Ana_100.A.projective_order_condition A f Y

theorem exists_primitive_residue_multiple (m : structural_compatibility_condition_1) (ex : A.embedded_height_eq_normalized_log_height) (wl : A.exists_lattice_pair_for_endomorphism) (wo : A.matrix_data_polynomial_measure_condition) (tr : polynomial_relation_condition_58) (homogeneous_relation_matrix : polynomial_degree_condition_121) (matrix_map_mul_1 : polynomial_evaluation_condition_48) (st : polynomial_specialization_condition_84) (cont_diff_at_smul_fderiv_apply : eventually_exists_automorphic_matrix) : polynomial_relation_condition_49 := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (cont_diff_at_smul_fderiv_apply A N d f Y hd y D) w)
    (homogeneous_relation_matrix N d f Y W O a b x hd y n w g p) (matrix_map_mul_1 N d f Y W O a b x hd y n w g u))

end Ana_100.P
