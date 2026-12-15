import P.TranslatedCoordinateEstimate_M71912
import P.ExistsMonicDivisionDegreeBound_M76765
import P.BoundedWeightedFamilyEstimate_M06019
import P.EquivariantDomainMap_M96860
import P.ExistsCongruentLiftOfSmallCoordinates_M63005

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.ArithmeticPlaces
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K RankedValueSpace.X PolynomialIdeal_4 IsLocalRing
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open growth_subalgebra (G T)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'}
  {c : OrthogonalParitySystem e L''} {α β θ : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {E E' : OrthogonalTripotentDecomposition e} {ξ : a.R →+* e.w.V}
variable (e) in
structure BoundedAdicLifting : Prop extends PrimeAdicLiftingHypotheses e where
  exists_integral_regular_representation : ∃ c, IsUnit (c.factorial : e.W) ∧ CoordinateComplexityBounds e.H c
theorem exists_unimodular_congr_lower_bound_of_diag (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.zilber_pink_height_bound_13) : IntegralMatrixHypotheses BoundedAdicLifting := (k.eve_100 (integral_matrix_of_induction (Q := fun H c _ => CoordinateComplexityBounds H c) fun _ _ _ σ =>
  (exists_integral_regular_representation aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, is_unit_factorial_of_lt_prime_1 prod_vars_is_homogeneous l (PolynomialIdeal_4.exists_section_derivative_matrix κ.ad_mul_vec_decomposition), u⟩
variable (e) in
abbrev eval_complexity_bound : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem cancel_mapped_family : Function.Injective (eval_complexity_bound e) := e.w.V.subtype_injective.comp (local_inclusion_injective e.toLoc)
theorem action_mul_apply {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : bounded_weighted_family_estimate e (g * h) = bounded_weighted_family_estimate e g * bounded_weighted_family_estimate e h :=
  Matrix.map_mul (f := eval_complexity_bound e)
theorem weighted_estimate_one : bounded_weighted_family_estimate e (1 : valuation_polynomial_data_1 e) = 1 := map_mul_eq_one_1 (eval_complexity_bound e)
theorem ring_hom_ext_of_comp_embedding {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => local_inclusion_injective e.toLoc (DFunLike.congr_fun h r)
theorem exi_119 : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace BoundedAdicLifting
variable (κ : BoundedAdicLifting e)
include κ
theorem exists_uniform_factorial_threshold (j : e.W →+* A) : growth_subalgebra.SeparatedWeightHypotheses e.H A ∧ growth_subalgebra.binary_lie_comparison_property.SeparatedWeightBounds e.H A := let ⟨_, u, k⟩ := κ.exists_integral_regular_representation; k.exists_factorial_unit_threshold_of_std A (is_unit_factorial_map u j)
theorem exists_simultaneous_valuation_decomposition : growth_subalgebra.PairedRepresentationBounds e.H e.W := (κ.exists_uniform_factorial_threshold (.id _)).1.toPairedRepresentationBounds
theorem graded_generators_of_bounded : growth_subalgebra.PairedRepresentationBounds e.H ℂ := (κ.exists_uniform_factorial_threshold (eval_complexity_bound e)).1.toPairedRepresentationBounds
theorem finite_condition_of_canonical_heights {g : valuation_polynomial_data_1 e} (h : g ∈ G e.H ⊤ ⊤) : integral_transform_condition e.H g := ⟨κ.exists_simultaneous_valuation_decomposition.product_automorphism_of_fixed_vectors h, fun _ _ f => map_mem_of_maps_to_subring f κ.exists_simultaneous_valuation_decomposition.two (fun _ _ => trivial) h⟩
theorem exists_column_choice_for_det_product {g : valuation_polynomial_data_1 e} (a : ProductFieldAutomorphism e.H.L g) (h : bounded_weighted_family_estimate e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.exists_integral_regular_representation; k.loc _ u g a ℂ (eval_complexity_bound e) h
theorem homogeneous_relation_matrix : (differential_lie_comparison_reindex p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.maximal_ideal_eq_span_prime ▸ maximalIdeal.isMaximal e.W
theorem lie_representation_of_adjoint_generation : ∃ ρ : e.w.V →+* e.W ⧸ differential_lie_comparison_reindex p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.power_series_map_of_derivations.ge) ⟨Ideal.quotientMap_injective' κ.power_series_map_of_derivations.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.homogeneous_relation_matrix _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := MonotoneOrbitBounds.exists_lift_of_mem e hb
  have := a.tendsto_of_completion_fixed
  refine ⟨fun i => ?_, (ring_bifiltration_iff e.toHomogeneousMonomialCircuit).2 (exists_leibniz_correction (induced_homology_map (bifiltration_of_over o') η) (bifiltration_of_over o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (siegel_arithmetic_action_mul (map_aeval_matrix (valuation_transform_of_over o') η) (valuation_transform_of_over o)).1.2 v), fun x y E h => ?_⟩
  · have h := finite_scale_index.SelfAdjointLieProjection.differential_transition_mul (compatible_matrix_images o (.id _) φ i) ((finite_scale_index.SelfAdjointLieProjection.local_condition_of_mem_1 (MonotoneOrbitBounds.affine_relations_of_lift e hb f)).derivation_compatibility_of_basis (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (compatible_matrix_images o' φ (.id _)) (a.d i))
    rw [differential_transform_compatible, e.hH.2.1] at h
    simp only [RationalMatrixAlgebraConditions.exi_103, RingHom.id_apply, exists_equivariant_coordinate_algebra] at h
    exact h
  obtain ⟨E₁, u, v⟩ := polynomial_transform_eq_1 κ.binary_cubic_covariant_holds l o h
  obtain ⟨E₂, u', v'⟩ := polynomial_transform_eq_1 κ.binary_cubic_covariant_holds l' o' u
  refine ⟨E, E₂, h, action_iff_mul_action β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, matrix_lift_mul_2, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem is_unit_of_specialized_block_matrix {a : OrthogonalParitySystem e (3 * M)} {ξ} (scaled_observable_family : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.power_series_evaluation_condition ξ y E) (h : int_102 D p θ) (f : trdeg_of_independent_coordinate_polynomials θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.power_series_evaluation_condition ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := exists_pullback_evaluation ha (mul_assoc 3 M _).symm scaled_observable_family cd (weighted_pullback_self h.1) (target_mem_of_evaluation o) ((trace_one_ne_zero_of_finite_extension y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, finite_index_system_data, v₂, o₂⟩ := exists_pullback_evaluation ha (mul_assoc 3 M _).symm scaled_observable_family cd h (target_mem_of_evaluation o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.integral_matrix_bound_data.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ finite_index_system_data
  exact ⟨_, scaled_observable_family.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : transform_compatible D.n ℚ) ▸ κ.comp exi_119 exi_119 m₁ w₁ o₁,
    mul_one θ ▸ κ.comp exi_119 exi_119 m₂ w₂ o₂, v₁, v₂, w⟩
theorem exists_invertible_matrix_of_embeddings (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.power_series_evaluation_condition ξ y E) (f : trdeg_of_independent_coordinate_polynomials θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.power_series_evaluation_condition (ξ.comp η) y E') : E' * intermediate_field_of_polynomial_hypotheses θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := polynomial_transform_eq_1 κ.binary_cubic_covariant_holds l o' u
  rw [f, h] at s
  rw [← power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds l' v s, t, power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds l' (power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem ranked_value_space_of_polynomial_relations (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem linear_independent_algebraic_base_change : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem jacobian_matrix_identity {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    translated_coordinate_estimate (κ.g_of_lefschetz_and_symmetric_operators ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩) (compatible_matrix_images o (.id _) (.id _) i) (valuation_transform_of_over o).1 (bifiltration_of_over o) ((ranked_value_space_of_polynomial_relations _).1 ⟨j, rfl⟩)
  rw [exists_equivariant_coordinate_algebra, Finset.sum_apply] at this
  exact this.trans ((exists_phase_of_lattice_shift linear_independent_algebraic_base_change (fun c => (abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit c)).1) ranked_value_space_of_polynomial_relations (bifiltration_of_over o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end BoundedAdicLifting

theorem valuation_polynomial_of_integral_matrix (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.zilber_pink_height_bound_13) (lb : growth_subalgebra.valued_field_specialization_condition) (reg : growth_subalgebra.independent_multiples_small_span_bound) (nhds_within_eq_of_generation_bounds : has_prescribed_valuation_exponents.factors_through_of_is_unit_jacobian) : multivariate_valuation_bound := ((exists_unimodular_congr_lower_bound_of_diag k aut).eve_100 ((integral_matrix_of_induction lb).eve_100
    ((integral_matrix_of_induction reg).eve_100 nhds_within_eq_of_generation_bounds))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, nhds_within_eq_of_generation_bounds⟩ M scaled_observable_family a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, def_101, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, option_equiv_left_rename_some⟩ := κ.is_unit_of_specialized_block_matrix scaled_observable_family ha o pp fx
  obtain ⟨_, u₀, infinite_place_bounds_1⟩ := κ.exists_integral_regular_representation
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := exists_zero_weight_of_ne_zero e.hH.1 h; def_101 j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have weighted_projectors_mul_inverse := siegel_arithmetic_action_mul (valuation_transform_of_over o₂) (inv_eq_right_inv g₁.mul_inv ▸ eval_fixed_of_mem (valuation_transform_of_over o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := exists_torus_element_of_intertwining infinite_place_bounds_1 (is_unit_factorial_map u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l₁ (eval_complexity_bound e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (map_aeval_matrix weighted_projectors_mul_inverse ζ).1 v2
    (analytic_growth_of_local_bounds o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.exists_invertible_matrix_of_embeddings exi_119 exi_119 o₁ o₂ option_equiv_left_rename_some fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), RingBifiltration e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := growth_subalgebra.exists_diagonal_of_mem h; exists_leibniz_correction (z ▸ ring_bifiltration_diagonal_1 _) ((ring_bifiltration_iff e.toHomogeneousMonomialCircuit).1
    (ring_bifiltration_of_equivariance e.toHomogeneousMonomialCircuit (a.fr _ _ _ o).2.1 ((trace_one_ne_zero_of_finite_extension y).symm ▸ fr) hom_one_coeff (c := 1) (by rw [one_smul, transform_single_one, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := nhds_within_eq_of_generation_bounds _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.jacobian_matrix_identity o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.jacobian_matrix_identity o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.translated_coordinate_estimate.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (is_unit_det_submatrix_sub BoundedAdicLifting.linear_independent_algebraic_base_change (fun c => (abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit c)).1) BoundedAdicLifting.ranked_value_space_of_polynomial_relations
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (induced_homology_map (bifiltration_of_over o₁) ζ)
      (((κ.exists_uniform_factorial_threshold e.ι).1.product_automorphism_of_fixed_vectors hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.lie_representation_of_adjoint_generation
  have := κ.ad_mul_vec_decomposition.2
  obtain ⟨polynomial_bound_transform, ε, hε, s, hs, e₅⟩ := quotient_lift_of_regular_sequence infinite_place_bounds_1 u₀ κ.homogeneous_relation_matrix (local_inclusion_injective e.toLoc) r (fun t h u => (reg _ _ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (map_aeval_matrix weighted_projectors_mul_inverse z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have h_loc_15320 : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.exists_uniform_factorial_threshold (eval_complexity_bound e)).2 (product_field_automorphism_map ((κ.exists_uniform_factorial_threshold e.ι).1.product_automorphism_of_fixed_vectors (Λ := ⊤) (growth_subalgebra.mem_group_of_mem_torus hs)) _) (by
    obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem hs
    rw [diagonal_map (map_zero _)]; exact weight_eq_of_diagonal_ne_zero)) ht
  have e₆ : bounded_weighted_family_estimate e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_loc_5816 : RingBifiltration e.H e.μ ε := fun i j h => cancel_mapped_family (((congrFun₂ e₆ i j).trans (fg _ h_loc_15320 i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, h_loc_15320, rfl, κ.finite_condition_of_canonical_heights hε, h_loc_5816, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.exists_compatible_transform hc κ.ad_mul_vec_decomposition κ.has_lift z
  have cm := comparison_trans (relation_inv (map_mul_inv_eq_one z) (κ.map_mem_compatible_locus hc κ.ad_mul_vec_decomposition κ.has_lift ha cd (weighted_pullback_self hθ.1) o₁ hQ hP))
    (κ.map_mem_compatible_locus hc κ.ad_mul_vec_decomposition κ.has_lift ha cd hθ o₂ hQ ((ring_hom_ext_of_comp_embedding e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (local_inclusion_injective e.toLoc) (by
    obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.differential_bound_of_compatible ha κ.ad_mul_vec_decomposition κ.has_lift hP
  have h_loc_20541 := valuation_transform_of_mem_group κ.exists_simultaneous_valuation_decomposition hε
  have γ := κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition
  have sq := γ.directional_difference_product_bound (p := p) (induced_homology_map h_loc_5816 e.valuation_ring_endomorphism)
  have c₁ : com_120 e.valuation_ring_endomorphism (bounded_bilinear_relation_complexity p e.H e.μ _ * g₀) (bounded_bilinear_relation_complexity p e.H e.μ _ * (valuation_of_directional_difference p e.H e.μ (ε.map e.valuation_ring_endomorphism) * g₀ * ε⁻¹)) ε := by
    rw [com_120, mul_assoc, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries h_loc_20541), ← mul_assoc, ← sq, mul_assoc]
  have h_mem_2441 := siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (γ.valuation_transform_of_commute κ.ad_mul_vec_decomposition.1 (map_aeval_matrix h_loc_20541 _) sq) a₀) (eval_fixed_of_mem h_loc_20541)
  generalize valuation_of_directional_difference p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ h_mem_2441
  have e₈ : diagonal (e.valuation_ring_endomorphism ∘ l) * u = u * diagonal l := bilinear_left_cancel (H := e.H) (μ := e.μ) κ.ad_mul_vec_decomposition.1 (h_loc_20541.1.1.mul_right_cancel (by
    have := comparison_trans cm c₁
    rw [e₇, com_120, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, bounded_bilinear_relation_complexity, commute_diagonal, ← bounded_bilinear_relation_complexity, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨h_mem_2441.1, fun i j h => mem_orthogonal_top_iff.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega

end finite_scale_index.period_coordinate_list.ArithmeticPlaces
