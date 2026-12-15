import P.EventuallyScaleEstimateOfLiftAndShadow_M33559
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ Λ' : IntegralLieBracketBasis l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : IsTerm p ε K F)
  {g b : transform_compatible n K} {ϱ h_loc_11591 : transform_compatible n F}
variable (H) in
def is_determinant_ideal : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.exists_uniform_valuation_bound_of_is_algebraic ν E.ζ * k.map E.τ
variable (H) in
def lang_equation_surjectivity : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem sigma_mem_subring (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.exists_independent_descent.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem BoundedProjectionData (g : transform_compatible n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.exists_independent_descent.1 _).symm
theorem OrthogonalParitySystem (g : transform_compatible n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.exists_independent_descent.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem common_quadratic_bound : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.exists_independent_descent.2.1.trans (one_mul _).symm)
theorem invariant_form_period : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.exists_independent_descent.2.2.1
theorem sigma_fixes_uniformizer : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.valuation_of_independent_coordinates.2.2.1, map_natCast])
theorem map_coeff_fixed (ν) : (H.exists_uniform_valuation_bound_of_is_algebraic ν E.v).map E.s = H.exists_uniform_valuation_bound_of_is_algebraic ν E.v := (map_end_pow_apply (E.s : F →+* F) ν _).trans (by rw [common_quadratic_bound, one_mul])
theorem map_mul_of_valuation_data (ν) : (H.exists_uniform_valuation_bound_of_is_algebraic ν E.v).map E.τ = H.exists_uniform_valuation_bound_of_is_algebraic ν E.ζ * H.exists_uniform_valuation_bound_of_is_algebraic ν E.v := (map_end_pow_apply (E.τ : F →+* F) ν _).trans (by rw [invariant_form_period, mul_le_pow_add])
theorem filtration_map_fixed (ν) : (H.exists_uniform_valuation_bound_of_is_algebraic ν E.ϖ).map E.σ = H.exists_uniform_valuation_bound_of_is_algebraic ν E.ϖ := (map_end_pow_apply (E.σ : K →+* K) ν _).trans (by rw [sigma_fixes_uniformizer])
theorem refinement_map : exists_ring_maps_with_nilpotent_images H ν E (g.map E.σ) = (exists_ring_maps_with_nilpotent_images H ν E g).map E.s := by simp only [multilinear_map_list_sum, Matrix.map_mul, map_coeff_fixed, BoundedProjectionData]
variable (γ : PolynomialMatrixConditions H E.W.toSubring)
include γ
theorem local_transfer_of_factorial_unit {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : transform_compatible _ O), 2 ≤ q →
    AffineRelationSystem c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.ProductFieldAutomorphism H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : lang_equation_surjectivity H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.d.two a
  have := E.valuation_of_independent_coordinates.1.1
  have := E.tendsto_of_completion_fixed.1
  have := E.tendsto_of_completion_fixed.2.2.1
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => sigma_mem_subring E _ a.2) p 1
    E.valuation_of_independent_coordinates.2.2.2.2.1.two_le (affine_relations_top_of_factorial_unit u) (fun a => (submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.1 _).2 (mem_of_scaled_integral E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.exists_independent_descent.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, map_uniformizer_zpow, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, assemble_one_eq_one⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, map_mem_generated_group γ.d.two mixed_anticommutator_eq_scaled_delta, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem reduction_to_complete_local_rings {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    AffineRelationSystem c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.exists_uniform_valuation_bound_of_is_algebraic ν ζ * k.map τ) : is_determinant_ideal H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift (valuation_matrix_structure E γ).d.two a
  have := E.tendsto_of_completion_fixed.2.1
  have := E.tendsto_of_completion_fixed.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, map_zeta_ratio_inv_action⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (std_add_char_one_mem E).1⟩, ⟨_, (std_add_char_one_mem E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have determinant_product_equations_of_fintype : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, map_zeta_ratio_inv_action, map_one, E.exists_independent_descent.2.2.2.2.2.1])
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, ν, mul_106⟩ := h Λ E.O τ ε ζ (affine_relations_top_of_factorial_unit (map_natCast (valuation_eval_hom_1 E) _ ▸ u.map (valuation_eval_hom_1 E) :)) (map_natCast (valuation_eval_hom_1 E) _ ▸ u'.map (valuation_eval_hom_1 E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, determinant_product_equations_of_fintype, Units.val_one, map_one], fun i f => E.exists_independent_descent.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← map_zeta_ratio_inv_action])⟩ determinant_product_equations_of_fintype
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.exists_independent_descent.2.2.2.2.1]; rfl))) (fun a => (submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, map_mem_generated_group (valuation_matrix_structure E γ).d.two shifted_commutator_sandwich_eq_zero, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix mul_106).trans ?_)⟩
  rw [map_mul, map_end_pow_apply, map_zeta_ratio_inv_action]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem valuation_comparison_of_linear_forms (ta : is_determinant_ideal H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * h_loc_11591 = 1) (a : h_loc_11591 * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.exists_uniform_valuation_bound_of_is_algebraic ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (h_loc_11591 * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = h_loc_11591 * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 _ e), pow_succ]; rfl
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, ν, mul_106⟩ := ta _ _ a (by rw [c, E.exists_independent_descent.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := definable_forall_complex γ.d.exists_uniformization_lattice (paired_compatibility_data E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← matrix_pow_prod_add_single, span_power_bound_scales, zpow_natCast, E.exists_independent_descent.2.2.2.2.2.1, endomorphism_product_single, mul_one] at mul_106
  generalize ν - (ε : ℤ) • η = ν at b mul_106
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := inv_mem_and_mul_eq_one (pol_113 E γ).d.toPairedRepresentationBounds shifted_commutator_sandwich_eq_zero
  obtain ⟨g, hg⟩ := exi_145 E (M := ϱ * (k⁻¹ * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul_of_valuation_data, ← analytic_growth_of_local_bounds e (ϱ.map _), ← analytic_growth_of_local_bounds connected_invariant_open_comparison (h_loc_11591 * _), mul_106]
    simp only [mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.τ scaled_product_le_scaled_sq), analytic_growth_of_local_bounds (rpow_two_div_eq ν E.ζ)])
  exact ⟨g, height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (hg ▸ mul_mem h (mul_mem (filtration_antitone le (g_mono_of_inseparable_residue_comparison le_top ad_mul_vec_eq_inclusion_mul_ad_mul_projection)) (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _)))), ν, b, k, shifted_commutator_sandwich_eq_zero, by
    simp only [hg, mul_assoc, analytic_growth_of_local_bounds (weight_neg_mul_weight ν E.v), connected_invariant_open_comparison, mul_one]⟩
theorem exists_refinement_preimage (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), exists_ring_maps_with_nilpotent_images H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := exi_145 E (M := H.exists_uniform_valuation_bound_of_is_algebraic ν E.v * g.map E.ι * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, diagonal_mul_mul_diagonal_apply, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.exists_independent_descent.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (mem_homogeneous_monomial_circuit_1 h a b f))
    exact ⟨_, by rw [e, ← map_uniformizer_zpow, ← map_mul]⟩)
  exact ⟨j, height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (hj ▸ mul_mem (mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _)) (map_mem_matrix_group E γ h)) (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _))), by
    simp only [multilinear_map_list_sum, hj, mul_assoc, analytic_growth_of_local_bounds (weight_neg_mul_weight ν E.v), weight_neg_mul_weight, mul_one]⟩
theorem exists_adic_conjugate (la : lang_equation_surjectivity H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : PrimeAdicLiftingHypotheses H Λ E.W.toSubring E.ϖ g 0) (c : exists_ring_maps_with_nilpotent_images H ν E g ∈ block_upper_half_plane_matrix E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), exists_ring_maps_with_nilpotent_images H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  obtain ⟨Λ', L⟩ : ∃ Λ' : IntegralLieBracketBasis l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_bounded_integral_realization E γ hν L h c
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := la _ k shifted_commutator_sandwich_eq_zero
  obtain ⟨h_le_4472, distinguished_value_2, h_loc_9460⟩ := inv_mem_and_mul_eq_one h_loc_13039 mixed_anticommutator_eq_scaled_delta
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_refinement_preimage E γ (ν := ν) (fun v a => ((L v).1 a).2) (g_mono_of_inseparable_residue_comparison le_top h_le_4472)
  replace derivation_coordinate_eq_sum := filtration_antitone le derivation_coordinate_eq_sum
  obtain ⟨tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924⟩ := inv_mem_and_mul_eq_one h_loc_13039 derivation_coordinate_eq_sum
  refine ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value ▸ map_mem_valuation_group E γ (filtration_antitone le h_le_4472), plane_curve_parametrization_sum E γ hν (mul_mem (mul_mem tensor_valuation_bound h.pow_mul_mem_of_span_mul_le)
    (map_mem_of_maps_to_subring (E.σ : K →+* K) h_loc_13039.two (fun _ _ => trivial) derivation_coordinate_eq_sum)) ?_⟩
  have := mul_106.exists_alg_equiv_of_fixed_values ((mapped_block_mem_iff E).2 (mem_matrix_set_of_mem_group γ mixed_anticommutator_eq_scaled_delta)) ((mapped_block_mem_iff E).2 (mem_matrix_set_of_mem_group γ (map_mem_of_maps_to_subring (E.σ : K →+* K) h_loc_13039.two (sigma_mem_subring E) h_le_4472)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, map_mul_eq_one_1 E.σ distinguished_value_2, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, refinement_map, deriv_eq_sub_base_value, ← BoundedProjectionData, left_inv_eq_right_inv (show exists_ring_maps_with_nilpotent_images H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← deriv_eq_sub_base_value, ← map_mul, h_loc_22924, map_one]) (map_mul_eq_one_1 E.ι h_loc_9460)]
theorem compare_etale_solutions (ta : is_determinant_ideal H E) (la : lang_equation_surjectivity H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : IntegralValuations_3.NumberFieldApproximationData H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * h_loc_11591 = 1)
    (d : h_loc_11591 * b.map E.ι * ϱ ∈ T H ⊤) (a : h_loc_11591 * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : h_loc_11591 * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : complex_vector_locus l) (m : ℕ → Fin l → ℤ), Mat_100 H w (h_loc_11591 * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, Mat_100 H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (homogeneous_pullback_vanishing Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.exists_uniform_valuation_bound_of_is_algebraic ν E.v * k)) ∧ ∃ y : transform_compatible n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        h_loc_11591 * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ h_loc_11591 * y.map E.ι * ϱ * exists_uniform_fixed_space_bounds H (hom_200 E m) = h_loc_11591 * b.map E.ι * ϱ := by
  have σ := γ.d.exists_uniformization_lattice
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  have h_loc_18904 := valuation_matrix_structure E γ
  have φ := valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1
  have ψ := valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.1
  obtain ⟨w, hw⟩ := exists_normalizer_action h_loc_18904 a'
  obtain ⟨w', hw'⟩ := exists_normalizer_action h_loc_18904 a
  have o : zpow_mul_mem_padic_int_iff w ^ ε = 1 := eq_one_of_fixes_weights σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((exists_uniform_residue_bound (show 1 = h_loc_11591 * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.exists_independent_descent.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (exists_bounded_nonvanishing_multiplier E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, deformed_anticommutator⟩ := exists_bounded_eliminant_of_invariant_family (H := H) E.valuation_of_independent_coordinates.2.2.2.2.2 o
  have lv : ∀ {M : transform_compatible n F} {w η}, M ∈ N H Λ E.O.toSubring → Mat_100 H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (homogeneous_pullback_vanishing Λ η) E.O.toSubring :=
    fun a b c => mem_weight_subgroup_of_block_diagonal h_loc_18904.x h_loc_18904.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, symmetric_shear_conjugation, ν, hν, k, shifted_commutator_sandwich_eq_zero, r⟩ := valuation_comparison_of_linear_forms E γ ta (Λ' := homogeneous_pullback_vanishing Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one h_loc_13039 symmetric_shear_conjugation
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.exists_uniform_valuation_bound_of_is_algebraic ν E.v * k := ⟨_, rfl⟩
  have h_le_4518 : θ ∈ G H (homogeneous_pullback_vanishing Λ χ) ⊤ := hθ ▸ mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _)) (g_mono_of_inseparable_residue_comparison le_top shifted_commutator_sandwich_eq_zero)
  obtain ⟨h_loc_18791, h_loc_8123, h_arg_12306⟩ := inv_mem_and_mul_eq_one h_loc_14258 h_le_4518
  rw [← hθ] at r
  obtain rfl : h_loc_11591 = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ mul_reverse_mul_eq_one (map_mul_eq_one_1 E.ι g2) h_loc_8123)
  have pair_eq_code_of_equality : ∀ y : transform_compatible n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, matrix_submodule_bound_combined⟩ := exists_bounded_conjugate_cocharacter γ ψ c hb symmetric_shear_conjugation (η := χ) (height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (by
    have := mul_mem (mul_mem h_le_4518 (binary_lie_comparison_property.mem_group_of_mem_torus d)) h_loc_18791
    rwa [pair_eq_code_of_equality, mul_assoc θ⁻¹, analytic_growth_of_local_bounds h_loc_8123, mul_assoc _ θ, h_loc_8123, mul_one] at this))
  choose D hD using exists_dual_coordinate_expansion w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have dot_product_singleton_words : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (zpow_mul_mem_padic_int_iff w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have ad_cube_apply_eq_ad_apply : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.exi_104 (inv_mem_and_mul_eq_one h_loc_14258 a'.1).2.1).ex h_loc_14258 (inv_mem_and_mul_eq_one h_loc_14258 a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, matrix_submodule_bound_combined, ?_⟩
  change PrimeAdicLiftingHypotheses _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at dot_product_singleton_words
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at ad_cube_apply_eq_ad_apply
  generalize (fun i => D^[i] μ') = m at *
  have number_field_polynomial_data_2 : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← h_arg_6571 m dot_product_singleton_words]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := o097893 E h_loc_8123 (w := w) (by
    rwa [r, Matrix.map_mul, OrthogonalParitySystem, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining)] at hw) γ hν shifted_commutator_sandwich_eq_zero hθ m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply (fun i f => deformed_anticommutator _ number_field_polynomial_data_2 i f.2) hp
  obtain ⟨det_102, dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring⟩ := inv_mem_and_mul_eq_one h_loc_13039 s1
  have integral_base_of_positive_level : PrimeAdicLiftingHypotheses H (homogeneous_pullback_vanishing Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (PrimeAdicLiftingHypotheses.exi_104 h_loc_13039 (by
    have := ((PrimeAdicLiftingHypotheses.G determinant_product_equations_of_pos).equivariant_parametrization_mul (.exists_uniform_valuation_bound_of_is_algebraic (ϖ := E.ϖ) (m 0))).adic_lift_combine (.G (inv_mem_and_mul_eq_one h_loc_13039 mul_vec_eq_zero_of_det_ne_zero).1)
    rwa [mul_assoc _ (H.exists_uniform_valuation_bound_of_is_algebraic (-m 0) _), weight_neg_mul_weight, mul_one, mul_assoc, (inv_mem_and_mul_eq_one h_loc_13039 mul_vec_eq_zero_of_det_ne_zero).2.1, mul_one] at this) dominates_ackermann_of_graded_generators)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * exists_uniform_fixed_space_bounds H (hom_200 E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [pair_eq_code_of_equality, mul_assoc _ θ, ← mul_one (θ * _), ← h_arg_12306, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, inv_seven_mem_valuation_subring, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at integral_base_of_positive_level f1
  obtain ⟨η, u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_torus_uniformizer_decomposition φ d
  have ist_101 := weight_pairing_of_twisted_conjugacy h_loc_18904 φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (std_add_char_one_mem E) (invariant_form_period E) e (OrthogonalParitySystem E b) a'.1 hw u1 mem_subfield_of_algebraic_sequence
  have ite_101 := weight_pairing_of_twisted_conjugacy h_loc_18904 φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (common_quadratic_bound E) e ((BoundedProjectionData E b).symm.trans (by rw [bs])) a.1 hw' u1 mem_subfield_of_algebraic_sequence
  obtain ⟨u', triple_sub_one_mul_eq_zero, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.exists_uniform_valuation_bound_of_is_algebraic (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (mem_coordinate_space_iff.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (std_add_char_one_mem E) i).1,
        E.O.toSubring.neg_mem (pow_mem (std_add_char_one_mem E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (germ_inverse_identities (H := H) (hom_200 E m))).mul_right_cancel ?_⟩
    rw [f1, mem_subfield_of_algebraic_sequence, cocharacter_eq_diagonal_powers, cocharacter_eq_diagonal_powers, mul_assoc, mul_assoc, germ_map_mul_1, germ_map_mul_1]
    refine congrArg (u * exists_uniform_fixed_space_bounds H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, hom_200, adjoint_conjugate_bracket_coordinates, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (eq_zero_of_weight_orthogonal (Λ := homogeneous_pullback_vanishing Λ χ) σ (sub_zero (η - _) ▸ parameter_sub_mem φ h_loc_18904
    ((PrimeAdicLiftingHypotheses.G (binary_lie_comparison_property.mem_group_of_mem_torus triple_sub_one_mul_eq_zero)).equivariant_parametrization_mul (.exists_uniform_valuation_bound_of_is_algebraic _)) (u4 ▸ PrimeAdicLiftingHypotheses.exists_alg_equiv_of_fixed_values φ h_loc_14258 h_le_4518 h_loc_8123 (integral_base_of_positive_level.map E.ι h_loc_13039.two fun a => (E.int a).2).exists_bounded_local_ideal_expansion))
      fun i f => deformed_anticommutator _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (ist_101 v) (number_field_polynomial_data_2 v)) i f.2)
  rw [sub_self, span_power_zero_eq_one, mul_one] at u4
  have le : ∀ i, H.wt i ∈ homogeneous_pullback_vanishing Λ χ → H.wt i ∈ homogeneous_pullback_vanishing Λ (∑ i ∈ Finset.range ε, m i) := fun i f => mem_orthogonal_top_iff.2 ⟨f.1, deformed_anticommutator _ number_field_polynomial_data_2 i f.2⟩
  have n1 := lv a hw' ite_101
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, BoundedProjectionData, mul_assoc, analytic_growth_of_local_bounds h_loc_8123, map_mul_eq_one_1 E.s h_loc_8123, mul_one]
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := inv_mem_and_mul_eq_one h_loc_14258 shifted_commutator_sandwich_eq_zero
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := exists_adic_conjugate E γ la hν ((adic_lifting_of_twisted_difference γ ψ (E.σ : K →+* K) (sigma_mem_subring E) (sigma_fixes_uniformizer E) symmetric_shear_conjugation (height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (group_mem_of_weights_le h_le_4518 le) (g_mono_of_inseparable_residue_comparison le_top n1)) (map_mem_of_maps_to_subring (E.s : F →+* F) h_loc_14258.two (fun _ _ => trivial) (group_mem_of_weights_le h_loc_18791 le))))).equivariant_parametrization_mul
      ((integral_base_of_positive_level.mono le).map (E.σ : K →+* K) h_loc_13039.two (sigma_mem_subring E)).exists_bounded_local_ideal_expansion) (by
    convert mem_matrix_set_of_mem_group h_loc_18904 (mul_mem (mul_mem (group_mem_of_weights_le shifted_commutator_sandwich_eq_zero le) n1) (map_mem_of_maps_to_subring (E.s : F →+* F) h_loc_14258.two (fun a => (E.iso a).1.2)
      (mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus triple_sub_one_mul_eq_zero) (group_mem_of_weights_le mul_106 le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, multilinear_map_list_sum, Matrix.map_mul, f2, BoundedProjectionData, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.exists_uniform_valuation_bound_of_is_algebraic ν E.v by rw [hθ, mul_assoc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_one], show k = H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v * θ by rw [hθ, analytic_growth_of_local_bounds (weight_neg_mul_weight _ _)]]
    simp only [Matrix.map_mul, map_coeff_fixed, mul_assoc])
  obtain ⟨coordinate_ratio_bound, h_loc_22924, h_loc_21479⟩ := inv_mem_and_mul_eq_one h_loc_14258 deriv_eq_sub_base_value
  have map_ring_bifiltration_exp_mul_exp : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, analytic_growth_of_local_bounds lift_compatibility_of_intertwining, mul_assoc, lift_compatibility_of_intertwining, mul_one]
  refine ⟨_, mul_mem symmetric_shear_conjugation (filtration_antitone inf_le_left derivation_coordinate_eq_sum), ν, hν, ⟨_, mul_mem coordinate_ratio_bound (group_mem_of_weights_le shifted_commutator_sandwich_eq_zero le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [pair_eq_code_of_equality, map_ring_bifiltration_exp_mul_exp, u4]; exact triple_sub_one_mul_eq_zero, by rw [pair_eq_code_of_equality, map_ring_bifiltration_exp_mul_exp, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← analytic_growth_of_local_bounds (rpow_two_div_eq ν E.v) (j.map E.ι * _), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) _),
      ← multilinear_map_list_sum, mul_assoc, analytic_growth_of_local_bounds h_loc_22924]
  · convert filtration_antitone inf_le_left tensor_valuation_bound using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, analytic_growth_of_local_bounds lift_compatibility_of_intertwining, Matrix.map_mul, RingHom.coe_coe]
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
