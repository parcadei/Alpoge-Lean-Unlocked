import P.FiniteRelationWitnesses_M18392
import P.PeriodLatticeTransform_M23627
import P.InvariantSiegelFamily_M34855
import P.WeightPairingOfTwistedConjugacy_M52665
import P.FinitelyGeneratedRelAlgClosedBase_M71941

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter Topology Metric MvPolynomial PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData complex_family_growth power_series_order_ideal)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym is_matrix_lie_algebra)
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily siegel_uniformization_1 LocalSiegelChart IntegralMatrixAction InvariantPrincipalOpenData conjugate_point_condition period_relation_action)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure SignedConeAction {g : ℕ} (B : PeriodDomainRepresentation g) (r L M : ℕ) where
  c : holds_after_finite_extension.HomogeneousConePresentation B.D
  ε : is_admissible_matrix.iterated_ratio_analytic_criterion g r L →* ℤˣ
  a : is_admissible_matrix.iterated_ratio_analytic_criterion g r L × B.D.norm_kronecker_eq_mul M → (right_index_finset (g + r) ⊕ Fin c.N → ℂ) → right_index_finset (g + r) ⊕ Fin c.N → ℂ
  ρ : is_admissible_matrix.iterated_ratio_analytic_criterion g r L × B.D.norm_kronecker_eq_mul M →* Matrix (power_series_order_ideal (g + r) ⊕ Fin B.D.n) (power_series_order_ideal (g + r) ⊕ Fin B.D.n) ℤ
  (LocalConjugateCompatibility IsTerm : Matrix (power_series_order_ideal (g + r) ⊕ Fin B.D.n) (power_series_order_ideal (g + r) ⊕ Fin B.D.n) (MvPolynomial (right_index_finset (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : right_index_finset (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ is_admissible_matrix.holds_for_admissible_forms.commutator_eq_pairing_smul g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : right_index_finset (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ is_admissible_matrix.holds_for_admissible_forms.commutator_eq_pairing_smul g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : right_index_finset (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ is_admissible_matrix.holds_for_admissible_forms.commutator_eq_pairing_smul g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : IsTerm * LocalConjugateCompatibility = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : SiegelGeometry.upper_half_plane_relation (g + r) ℂ) 0 0 (B.D.exi_101 B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : SiegelGeometry.upper_half_plane_relation (g + r) ℂ) 0 0 (B.D.exi_101 B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.exi_101 B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1.1 (v ∘ .inl)) (c.cd (arithmeticAction_1 γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, LocalConjugateCompatibility.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    IsTerm.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : PeriodDomainRepresentation g} (G : SignedConeAction B r L M)
abbrev SignedConeAction.exists_iterate_stable_prime_subset : TranslatedThresholdFamily := ⟨_, _, _, _, G.a, G.ρ, G.LocalConjugateCompatibility, G.IsTerm, _, G.op, G.law, G.inv⟩
def SignedConeAction.field_range_le_of_ratios_generate (v : right_index_finset (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def signed_cone_action_principle (Q : ∀ (g r L M : ℕ) (B : PeriodDomainRepresentation g), SignedConeAction B r L M → Prop) : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def number_field_valuation_condition_63 : Prop := ∀ g r L M (B : PeriodDomainRepresentation g) ε, ∃ G : SignedConeAction B r L M, G.ε = ε
def block_diagonal_representation_extension : Prop := ∀ g r L M M' (B : PeriodDomainRepresentation g) c₀ (X : is_admissible_matrix.holds_for_admissible_forms.HomogeneousConePresentation g r M' L c₀) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, SiegelGeometry.holds_for_admissible_forms.scalar_tower_polynomial_comparison x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : SignedConeAction B r L M) (U : siegel_uniformization_1 G.exists_iterate_stable_prime_subset (Fin X.n ⊕ Option κ)) (v₁ : _) (C : LocalSiegelChart U v₁), G.field_range_le_of_ratios_generate v₁ = x ∧ U.Γ = ⊤ ∧ holds_after_finite_extension.FilteredValuationUnit U ∧
    (∃ P, holds_after_finite_extension.uniformization_ideal_condition U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.field_range_le_of_ratios_generate v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = exists_intermediate_field_with_indep_generators θ k₀ (G.field_range_le_of_ratios_generate v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.extended_automorphy_subgroup (v ∘ .inl)) 0 0 Y
def number_field_valuation_condition_140 : Prop := signed_cone_action_principle fun _ _ _ _ B G => ∃ R : H.IntegralFieldRealization B.E G.exists_iterate_stable_prime_subset, ∀ j v, R.pt j v = B.image_kernel_factorizations (G.field_range_le_of_ratios_generate v)
def block_diagonal_integral_action : Prop := signed_cone_action_principle fun g _ _ _ B G => ∃ R : IntegralMatrixAction G.exists_iterate_stable_prime_subset ((power_series_order_ideal g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting (G.field_range_le_of_ratios_generate v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.field_range_le_of_ratios_generate v).2)) 0 0 0
def number_field_valuation_condition_188 : Prop := signed_cone_action_principle fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G.exists_iterate_stable_prime_subset d e)) Γ
  (𝔥 : Submodule ℂ (holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset ℂ)), InvariantPrincipalOpenData h S Γ → IsConnected S → is_matrix_lie_algebra 𝔥 → (∀ γ ∈ Γ, SiegelGeometry.holds_for_admissible_forms.matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : RootCorootAxioms B.E.n, (∀ p ∈ S, B.E.ultrafilter_bounded U (B.image_kernel_factorizations (G.field_range_le_of_ratios_generate p.2.1)) ∧
    ∀ q ∈ S, B.image_kernel_factorizations (G.field_range_le_of_ratios_generate q.2.1) ∈ B.E.analytic_sequence_of_auxiliary_hypotheses U (B.image_kernel_factorizations (G.field_range_le_of_ratios_generate p.2.1))) ∧
    ∀ a, fib_100.thi_100 B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def local_valuation_condition_13 : Prop := holds_after_finite_extension.commutator_in_span_conjugate_differences → H.auxiliary_polynomial_valuation_comparison → number_field_valuation_condition_140 → block_diagonal_integral_action → number_field_valuation_condition_188
def admissible_forms_of_analytic_hypotheses : Prop := is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_condition_12 → is_admissible_matrix.holds_for_admissible_forms.number_field_polynomial_height_condition_6 → holds_after_finite_extension.exists_local_siegel_curve_relations → holds_after_finite_extension.local_period_chart_of_vacuum_relations → holds_after_finite_extension.analytic_section_of_local_period_chart → holds_after_finite_extension.bounded_hypersurface_condition_2 → analytic_regularity_hypothesis_3 → relation_witness_polynomial_condition → dyadic_bound_prod_subadditivity → block_diagonal_representation_extension → number_field_valuation_condition_188 → indexed_infinite_place_condition_1

def local_valuation_condition_28 : Prop := uniform_representation_condition fun g r M _ _ B κ _ θ => ∃ L, ∃ G : SignedConeAction B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : is_admissible_matrix.is_admissible_complex_matrix g r M × κ) (m : ℕ) (e : is_admissible_matrix.is_admissible_complex_matrix g r M × κ → Fin m)
  (Ω : Set (holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset)) (φ : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset → Fin m → ℂ) (H : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset → holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset ℂ) (X : holds_after_finite_extension.right_index_finset G.exists_iterate_stable_prime_subset → holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset → holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset)
  (a : holds_after_finite_extension.right_index_finset G.exists_iterate_stable_prime_subset → Fin m → MvPolynomial (Fin m) ℂ) (C : holds_after_finite_extension.right_index_finset G.exists_iterate_stable_prime_subset → holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.exists_iterate_stable_prime_subset.X | h (G.field_range_le_of_ratios_generate v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (G.field_range_le_of_ratios_generate v) c₀ ≠ 0 ∧
    φ v ∘ e = exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ (G.field_range_le_of_ratios_generate v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ holds_after_finite_extension.complex_period_condition v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : holds_after_finite_extension.right_index_finset G.exists_iterate_stable_prime_subset → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def global_valuation_condition_6 : Prop := uniform_representation_condition fun _ r M _ _ B _ _ θ => ∀ V, SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, SiegelGeometry.F.domain_pair_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (period_function_space_2 M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, lie_subspace_compatible l x ∧
    IsLeast {Z | period_function_space_2 M ⊥ Z ∧ W ⊆ Z} (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x))
def global_valuation_condition_12 : Prop := G.analytic_extension_condition_55 → hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → analytic_hypothesis_2 → relation_witness_polynomial_condition → arithmetic_height_compatibility → arithmetic_polynomial_degree_condition_2 → infinite_place_bound_condition_2 → theta_uniformity → block_diagonal_representation_extension → indexed_infinite_place_condition_1 → local_valuation_condition_28 → global_valuation_condition_6
def polynomial_differentiability_condition_2 : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → relation_witness_polynomial_condition → arithmetic_height_compatibility → arithmetic_polynomial_degree_condition_2 → infinite_place_bound_condition_2 → global_valuation_condition_6 → least_period_space_of_closed_set

def arithmetic_coefficient_bound_at_level : Prop := is_admissible_matrix.IntegralMatrixHypotheses fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : Equ_100) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    is_admissible_matrix.galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (𝒟.θ T) i ∈ k) → is_admissible_matrix.galois_equivariant_correspondence_growth.TorusCoordinateRealization M T k₁ y → is_admissible_matrix.galois_equivariant_correspondence_growth.NormalizedWeightCoordinates M 𝔲 T → is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_set_point_condition 𝔲 V T →
    DifferentialHeightData k (is_admissible_matrix.galois_equivariant_correspondence_growth.Gal_100 M 𝔲 T) t → ht y ≤ C * (field_height_constant k + t + Module.finrank ℚ k + ht a)
def level_orbit_membership_transfer : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : Equ_100) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = definable_coordinate_bounds (C.θ M y) i) →
  (∃ ξ, equivariant_coordinate_condition_1 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    matrix_subspace_map_condition (definable_coordinate_bounds (C.θ M y)) (definable_coordinate_bounds (C.θ M y')) O → matrix_subspace_map_condition (definable_coordinate_bounds (C.θ 3 y)) (definable_coordinate_bounds (C.θ 3 y')) O ∧
      (¬ H.CoprimeTripleSequence C y O → y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y} → y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y})
def polynomial_list_admissible_of_finite_place_bound : Prop := is_admissible_matrix.galois_equivariant_correspondence_growth.infinite_place_bound_1 → is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_place_bound_2 → arithmetic_coefficient_bound_at_level → field_height_constant_le_finrank_sq_add_sum → level_orbit_membership_transfer → hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → segment_estimate_of_transverse_separation → arithmetic_degree_compatibility → arithmetic_polynomial_degree_condition_2 → indexed_regular_condition → arithmetic_height_bound_at_level →
  ∀ S, even_theta_bound S → even_theta_relations_hold S → even_theta_relation_condition_1 S → even_theta_relations_condition_6 S → even_theta_height_alternative S → theta_relations_field_condition S → theta_degree_condition_1 S
def even_theta_condition_of_theta_field : Prop := Z.projection_valuation_condition → Z.uniform_weight_pairing_certificate → Z.multivariate_polynomial_condition_14 → Z.number_field_prime_condition_16 → Z.theta_congruence_up_to_sign → field_height_constant_le_finrank_sq_add_sum → ∀ S, even_theta_relations_condition_6 S
def PairedAnticommutationRelations {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) (v : transform_compatible D.n ℤ) : Prop :=
  ∀ σ u, C.GaloisLevelCompatibility σ y y u → ∀ M, 0 < M → ConjugatePeriodLattice M (u M * v) (v * u M)
def hypersurface_transform_relation (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (v w : transform_compatible D.n ℤ) : Prop := ∃ (V : RootCorootAxioms D.n) (N : ℕ) (p : transform_compatible D.n ℤ) (q : ℚ), D.ultrafilter_bounded V y ∧ D.HomogeneousMetricData V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (scaled_mul_mem_filtration D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def number_field_valuation_condition_12 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) y v w, PairedAnticommutationRelations C y v → hypersurface_transform_relation D y v w → PairedAnticommutationRelations C y w
def finite_place_condition_10 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → transform_compatible D.n ℤ) (B : ℝ), D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v → 2 ≤ B →
  (∀ i, SiegelGeometry.weighted_degree_sequence_condition.has_normalized_inverse_data B (x i)) → lie_matrix_subgroup.Stab (lie_matrix_subgroup.DomainScaleBound y y) (Set.range x) → ∃ V, D.ultrafilter_bounded V y ∧
    (∀ a ∈ D.pp y, a ∈ derivation_residue_set V ↔ ∀ z : transform_compatible D.n ℝ, (∀ i, Commute (lie_matrix_subgroup.etale_solution_span_pow (x i)) z) → lie_matrix_subgroup.DomainScaleBound a a z = 0) ∧
    ((∀ a ∈ derivation_residue_set V, lie_matrix_subgroup.DomainScaleBound a a (lie_matrix_subgroup.etale_solution_span_pow v) = 0) ∨ ∃ (w : transform_compatible D.n ℤ) (m : ℕ), hypersurface_transform_relation D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.pow_100 l (x i)) (H.pow_100 l w)) → l ∣ m)
end ArithmeticMatrix
