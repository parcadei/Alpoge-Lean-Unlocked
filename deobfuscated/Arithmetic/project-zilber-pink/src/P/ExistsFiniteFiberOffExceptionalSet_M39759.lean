import P.SumVanishesIffOnUniquenessSets_M85025
import P.HomogeneousVanishingBound_M87639
import P.ExistsBoundedAnnihilatorOfAeval_M13361

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialSpecialization_21
open Matrix finite_scale_index ArithmeticMatrix Set MvPolynomial
open is_admissible_matrix.subfield_descent (combine_coordinate_families mem_of_closed_of_elimination homogeneous_elimination_refl exists_nearby_value_with_bounded_finset)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le valuation_comparison_of_relations E)
open differentiable_function_integral_estimate.A (bounded_family_inter component_count_le block_normal_form_of_power_bound transfer_of_algebraic_independent_images val_166)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open DominatesAckermann (closed_and_bounded_of_bounded_family)
open PolynomialMethods.B (log_height_monomials_le_1 height_axioms_mul height_sum_elim)
open DirectSumDecomposition.bounded_field_representation (exists_common_denominator height_axioms_of_dependence)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem normalized_lie_matrix_bound (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, CommonFormallyEtaleHypersurfaceChart univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    is_relative_polynomial_zero_locus X θ univ δ W := ⟨{Q | CommonFormallyEtaleHypersurfaceChart univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem exi_113 [Fintype κ] (fx : PolynomialMatrix_4.ThetaLevelHypotheses) {𝒯} (dyadic_quadratic_valuation_bound : SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯) (hX : SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : differentiable_function_integral_estimate.theta_family_bound θ (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) X) ω X) (c : is_relative_polynomial_zero_locus X θ univ δ W) (l1 : ω ^ transfer_of_algebraic_independent_images (Fintype.card κ) + 1 ≤ δ)
    (exists_square_decomposition_of_quartic : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, HomogeneousEliminationData (θ y) (θ z)) :
    PolynomialMethods.B.EquivariantFiltrationFamily Y θ (δ ^ transfer_of_algebraic_independent_images (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  have h_loc_11205 : is_relative_polynomial_zero_locus X θ univ δ {z ∈ X | θ z ∈ U} := normalized_lie_matrix_bound (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have is_adic_complete_span_singleton := bounded_family_inter c h_loc_11205
  have product_mem_shifted_level : Y ⊆ X := s.trans (combine_coordinate_families (closed_and_bounded_of_bounded_family c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | HomogeneousEliminationData (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨product_mem_shifted_level (q x' m').1, homogeneous_elimination_refl _⟩).2) (power_growth_estimate_of_le_pow _ (closed_and_bounded_of_bounded_family is_adic_complete_span_singleton)).1)).trans
    (component_count_le fx dyadic_quadratic_valuation_bound (block_normal_form_of_power_bound fx dyadic_quadratic_valuation_bound hX l dX) l1 exists_square_decomposition_of_quartic is_adic_complete_span_singleton).1
  have u := product_mem_shifted_level (q x m).1
  have o : x ∈ {z ∈ X | HomogeneousEliminationData (θ x) (θ z)} := ⟨u, homogeneous_elimination_refl _⟩
  have k : ∀ {Z}, SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Z → x ∈ Z → {z ∈ X | HomogeneousEliminationData (θ x) (θ z)} ⊆ Z := fun z v w i => (mem_of_closed_of_elimination z u i.1 i.2).2 v
  refine ⟨⟨⟨exists_nearby_value_with_bounded_finset dyadic_quadratic_valuation_bound.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (closed_and_bounded_of_bounded_family is_adic_complete_span_singleton) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩, y2⟩ := (polynomial_bound_by_sixth_power ((fun y => {z ∈ X | HomogeneousEliminationData (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => exists_nearby_value_with_bounded_finset dyadic_quadratic_valuation_bound.ne (product_mem_shifted_level i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y mixed_anticommutator_eq_scaled_delta ((mem_of_closed_of_elimination (closed_and_bounded_of_bounded_family h_loc_11205) (product_mem_shifted_level mixed_anticommutator_eq_scaled_delta) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (mem_of_closed_of_elimination (exists_nearby_value_with_bounded_finset dyadic_quadratic_valuation_bound.ne (product_mem_shifted_level b)) (product_mem_shifted_level mixed_anticommutator_eq_scaled_delta) (z.2 i).2.1 y2).2 ⟨product_mem_shifted_level mixed_anticommutator_eq_scaled_delta, d⟩⟩
  exact fun w i => (mem_of_closed_of_elimination (exists_nearby_value_with_bounded_finset dyadic_quadratic_valuation_bound.ne u) (product_mem_shifted_level mixed_anticommutator_eq_scaled_delta.2) (y2 i).1 (y2 i).2).2 ((mem_of_closed_of_elimination (exists_nearby_value_with_bounded_finset dyadic_quadratic_valuation_bound.ne u) (product_mem_shifted_level mixed_anticommutator_eq_scaled_delta.2) u (y2 (v o)).2).1 o)
end

theorem frobenius_semilinear_generation {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem exists_approx_of_decomposition_invariant {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : complex_coordinate_condition n ℚ →ₗ[ℚ] V) (x : complex_coordinate_condition n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {e : TaggedMatrixPreservation D μ₀ r B 𝔲}
theorem root_element_polynomial_bound (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (s : matrix_transform_bound e R) (l : R.factorial * R ≤ N) : is_admissible_matrix.PolynomialExpressionBound (e.root_system_element ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.exists_integral_commutator_expansion x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [exists_approx_of_decomposition_invariant]
  refine frobenius_semilinear_generation (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := exists_common_denominator fun u : _ × _ => height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.root_system_element ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : SiegelGeometry.exists_derivation_over_algebraic_extension (1 : SiegelGeometry.GermExpressionBound (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem root_system_finite_index_span (a : EmbeddingWeightHypotheses) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (li : PolynomialMethods.B.intermediate_field_elimination_condition_1) (s : matrix_transform_bound e R) : fib_100.finite_index_span_condition (e.root_system_element ⊤).2 (E 4 R) := by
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
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.real_bound_of_theta_relations.1 (by
    rw [u, map_sum, exists_approx_of_decomposition_invariant e.ρ x]
    ext p q; simp [hc, is_admissible_matrix.algebraic_descent_of_valuation_tests, Matrix.sum_apply])
  rw [show fib_100.thi_100 B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • fib_100.thi_100 B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [fib_100.thi_100, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine frobenius_semilinear_generation (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := exists_common_denominator (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (PolynomialMatrix_4.con_101 (k := 3) h_loc_15100 (.mul (.norm_group_error_le (.measure_singleton_eq_zero le_rfl)) (.measure_singleton_eq_zero le_rfl))))⟩
end ArithmeticAlgebra.PolynomialSpecialization_21
