import P.ConvexCoordinateChart_M24587
import P.ExistsFiniteFiberOffExceptionalSet_M39759
import P.StageBoundMono_M44305
import P.ExistsUniformIntegralSpanBound_M83926
import P.PadicComplexValuation_M67588

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q.PolynomialSubmodules_1
open Matrix finite_scale_index ArithmeticMatrix
open PolynomialMatrix_4 (valuation_comparison_of_relations E)
open PolynomialMethods.B (log_height_monomials_le_1 height_axioms_mul height_sum_elim)
open DirectSumDecomposition.bounded_field_representation (exists_common_denominator height_axioms_of_dependence)
open PolynomialSpecialization_21 (exists_approx_of_decomposition_invariant)
open PolynomialMethods.K (product_coordinate_model_of_automorphic_norm o097893 ScaleDominates)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem frobenius_semilinear_generation {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (complex_coordinate_condition n ℚ)} (φ : complex_coordinate_condition n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : complex_coordinate_condition n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem height_bound_of_local_estimates {k : ℕ} {y z : complex_coordinate_condition n ℚ} (h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (l : n ≤ R) (h : HeightAxioms R y) (h' : ∀ i, PolynomialMethods.HeightAxioms (E k R) (z i)) :
    PolynomialMethods.HeightAxioms (E (k + 1) R) (∑ i, y i * z i) :=
  log_height_monomials_le_1 (height_sum_elim (B := R * E k R) _ fun i => height_axioms_mul (h i) (h' i)) (PolynomialMatrix_4.con_101 h_loc_15100 (.pow (.add (.mul (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion k R)) (.measure_singleton_eq_zero le_rfl))
    (.mul (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion k R)) (.measure_singleton_eq_zero le_rfl))) (.measure_singleton_eq_zero ((Finset.card_fin n).trans_le (PolynomialMatrix_4.exists_alg_hom_of_relations k l)))))

variable {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {e : TaggedMatrixPreservation D μ₀ r B 𝔲} {U : RootCorootAxioms n}
theorem root_element_polynomial_bound (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (s : matrix_transform_bound e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | HeightAxioms R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : is_admissible_matrix.PolynomialExpressionBound (e.root_system_element U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.exists_integral_commutator_expansion x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine frobenius_semilinear_generation e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := exists_common_denominator (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := height_bound_of_local_estimates (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.2.2.1 i u.1 u.2)
    rwa [exists_approx_of_decomposition_invariant e.ρ y, Matrix.sum_apply]
  refine ⟨(e.root_system_element U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : SiegelGeometry.exists_derivation_over_algebraic_extension (1 : SiegelGeometry.GermExpressionBound (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem root_system_finite_index_span (a : EmbeddingWeightHypotheses) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (li : PolynomialMethods.B.intermediate_field_elimination_condition_1) (s : matrix_transform_bound e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | HeightAxioms R x}) :
    fib_100.finite_index_span_condition (e.root_system_element U).2 (E 5 R) := by
  have h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R := s.2.2.1.1.1
  have directional_data_of_sequence : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (SiegelGeometry.power_series_order_ideal g × SiegelGeometry.power_series_order_ideal g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact valuation_comparison_of_relations h_loc_15100 (.mul (.add (.measure_singleton_eq_zero directional_data_of_sequence) (.measure_singleton_eq_zero directional_data_of_sequence)) (.add (.measure_singleton_eq_zero directional_data_of_sequence) (.measure_singleton_eq_zero directional_data_of_sequence)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (h_loc_15100.E 1) cd
    ((Fintype.card_fin _).trans_le (PolynomialMatrix_4.exists_alg_hom_of_relations 1 s.2.2.1.2.1.2.1.1)) fun p j => log_height_monomials_le_1 (height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.1.2.2.2 j p.1 p.2)) (PolynomialMatrix_4.le_expansion 1 R)
  generalize hP : (of fun (p : SiegelGeometry.power_series_order_ideal g × SiegelGeometry.power_series_order_ideal g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [exists_approx_of_decomposition_invariant, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.real_bound_of_theta_relations.2.1 _).1 (ArithmeticMatrix.L.descent_mul_eq a (e.exists_integral_commutator_expansion (Pi.single i 1)).1)
  have h : ∀ i j, PolynomialMethods.HeightAxioms (E 3 R) (fib_100.thi_100 B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [fib_100.thi_100, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.real_bound_of_theta_relations.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine log_height_monomials_le_1 (height_sum_elim (B := E 2 R * R) _ fun p => height_axioms_mul (PolynomialMatrix_4.exp_iterate_add 1 1 R ▸ ht j p) ?_) (PolynomialMatrix_4.con_101 (k := 2) h_loc_15100 (.pow (.add
        (.mul (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 2 R))) (.mul (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 2 R)))) (.measure_singleton_eq_zero (PolynomialMatrix_4.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.2.2.1 i _ _)
    · simpa using log_height_monomials_le_1 (height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.2.1 j i)) (PolynomialMatrix_4.le_expansion 3 R)
  have shifted_commutator_sandwich_eq_zero : ∀ x : complex_coordinate_condition n ℚ, B.ρ (∑ i, x i • c i) = is_admissible_matrix.algebraic_descent_of_valuation_tests (e.ρ x) := fun x => by
    rw [map_sum, exists_approx_of_decomposition_invariant e.ρ x]
    ext p q; simp [hc, is_admissible_matrix.algebraic_descent_of_valuation_tests, Matrix.sum_apply]
  have mul_106 : ∀ x : complex_coordinate_condition n ℚ, Fintype.linearCombination ℚ (fun i => fib_100.thi_100 B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      fib_100.thi_100 B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, fib_100.thi_100, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.real_bound_of_theta_relations.1 (u.trans (shifted_commutator_sandwich_eq_zero x).symm), ← mul_106]
  refine frobenius_semilinear_generation _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := exists_common_denominator fun j => height_bound_of_local_estimates h_loc_15100 s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, shifted_commutator_sandwich_eq_zero y, mul_106 y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (PolynomialMatrix_4.con_101 (k := 4) h_loc_15100 (.mul (.norm_group_error_le (.measure_singleton_eq_zero le_rfl)) (.measure_singleton_eq_zero le_rfl))))⟩

theorem submodule_condition_of_graded_generators (a : EmbeddingWeightHypotheses) (l1 : analytic_regularity_hypothesis_3) (h_loc_9589 : local_conjugate_weight_compatibility) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (li : PolynomialMethods.B.intermediate_field_elimination_condition_1) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) {F : ℕ → ℕ} (G : PolynomialMethods.GradedFractionGenerators F) :
    lie_closed_subspace_expression_bound (PolynomialMethods.mem_succ_of_bounded_iteration F) := by
  rintro n D μ₀ p g r B 𝔲 e R U matrix_transform_bound_mono_1 lie sp ⟨μ, m⟩
  have h_loc_15100 : PolynomialMethods.ContainsSpecialLinear_1 R := matrix_transform_bound_mono_1.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((h_loc_9589 n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have affine_product_remainder_le := matrix_transform_bound_mono_1.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := cont_diff_at_smul_fderiv_apply B.E R h_loc_15100 ⟨affine_product_remainder_le.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (affine_product_remainder_le.2.1.2 i j k))⟩
  obtain ⟨N, exists_symplectic_action_with_shift, N2⟩ := (hc _ _ (root_system_finite_index_span a arithmetic_valuation_condition_holds li matrix_transform_bound_mono_1 sp)).1 _ no.2
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G h_loc_15100) (E 1 R) 1 := ⟨special_linear_of_iterate G (m := 0) h_loc_15100 le_rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G h_loc_15100) (E 5 R) 1 := ⟨special_linear_of_iterate G (m := 0) h_loc_15100 le_rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G h_loc_15100) c 4 := ⟨cl.trans (PolynomialMethods.K.generated_subring_le G (n := 4) (by norm_num) R)⟩
  exact ⟨root_element_polynomial_bound arithmetic_valuation_condition_holds matrix_transform_bound_mono_1 lie sp (o097893 (product_coordinate_model_of_automorphic_norm G h_loc_15100) _ 99), N, exists_symplectic_action_with_shift.trans (o097893 (product_coordinate_model_of_automorphic_norm G h_loc_15100) _ 99), N2⟩
end ArithmeticAlgebra.Q.PolynomialSubmodules_1
