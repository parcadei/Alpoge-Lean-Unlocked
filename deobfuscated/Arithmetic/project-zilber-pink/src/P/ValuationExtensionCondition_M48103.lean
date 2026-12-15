import P.EmbeddingWeightHypotheses_M35156
import P.PadicComplexValuation_M73946

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix finite_scale_index PeriodDomainRepresentation
open SiegelGeometry.F (exists_valuation_comparison_family)
def finite_cover_by_compatible_pairs : Prop := uniform_hypersurface_condition fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (matrix_transformation_group B.E.n × B.D.CompactDomainData)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, is_admissible_matrix.period_matrix_bound_3 c x.1 → B.D.CompatibleValuationFamily P c x.2 → ∃ p ∈ F, CompatibleValuationFamily p.1 p.2 c' x
def valuation_extension_finite_matrix_condition : Prop := fib_100.derivation_bound_principle fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : matrix_transformation_group E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.CompatibleValuationFamily P c y → D'.CompatibleValuationFamily P' c y' → E.CompatibleValuationFamily Q c' (fib_100.thi_100 e y y')
def valuation_extension_condition_13 : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : PeriodDomainRepresentation g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition B.D.n ℝ → κ' → ℂ) 𝒯 h_arg_14064, B.D.Base M θ 𝒯 → B.D.Base M' θ' h_arg_14064 → ∀ W,
    SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) W ↔ SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co L) θ')) W ∧ mem_of_iterate_smul_relation M W = W
def finite_matrix_condition_45 : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ W, is_arithmetic_subgroup D μ₀ Γ → (SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) W ↔
  SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) W ∧ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W)
def finite_matrix_extension : Prop := ∀ (D : IsHypersurfacePresentation) y, ∀ γ ∈ D.norm_kronecker_eq_mul 3, (∀ (n : ℕ) (x : Fin n → transform_compatible D.n ℤ) V, D.ultrafilter_bounded V y → lie_matrix_subgroup.Stab (lie_matrix_subgroup.DomainScaleBound y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ derivation_residue_set V ↔ ∀ z : transform_compatible D.n ℝ, (∀ i, Commute (lie_matrix_subgroup.etale_solution_span_pow (x i)) z) → lie_matrix_subgroup.DomainScaleBound a a z = 0) →
    (∀ i, lie_matrix_subgroup.etale_solution_span_pow (γ.1 * x i * (γ⁻¹).1) ∈ lie_matrix_subgroup.real_span_of_lattice (Set.range x)) → V.map (inv_height_bound_iff_mul_mem γ).mulVecLin = V) ∧
  ∀ v w, hypersurface_transform_relation D y v w → hypersurface_transform_relation D (arithmeticAction_1 γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end ArithmeticMatrix
