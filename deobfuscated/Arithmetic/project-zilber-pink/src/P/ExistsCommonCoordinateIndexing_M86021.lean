import P.ArithmeticCompatibilityOfThreeComparis_M21480

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.analytic_polynomial_bound_3
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.ProjectiveVarieties_1
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation Lie GermExpressionBound complex_of_rooted_direction_system exi_130 congruent_at_prime HomogeneousEliminationData exists_derivation_over_algebraic_extension number_field_evaluation_estimate)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform co iterated_ratio_analytic_criterion laurent_series_compatible polynomial_sum_bound ThetaMonodromyCriterion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {Γ : Subgroup (matrix_transformation_group n)}

theorem theta_proportional_of_odd (f : SiegelGeometry.SiegelCoordinateHypotheses) {γ : GermExpressionBound g} {σ : WittCoordinateLift g} (h : congruent_at_prime 4 γ.1 1) (m : σ ∈ exi_130 g) (k : SiegelGeometry.arithmeticAction_1 γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : SiegelGeometry.derivation_residue_set (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.coefficient_norm_1 g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.common_zeros_bound_1 g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, SiegelGeometry.PlaceSpecialization], fun A p => by simp [z A p, SiegelGeometry.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : exists_derivation_over_algebraic_extension γ.1 * J _ ℚ * (exists_derivation_over_algebraic_extension γ.1)ᵀ = J _ ℚ := ((f.matrix_nondegenerate g).2.1 γ).1
  rw [c (J _ ℚ), show (exists_derivation_over_algebraic_extension γ.1)ᵀ = exists_derivation_over_algebraic_extension γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : exists_derivation_over_algebraic_extension (γ * γ).1 = exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [germ_map_mul_1, germ_map_one]; simpa using this
  have mul_vec_eq_zero_of_det_ne_zero : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.matrix_family_condition_5 _ γ.1 v 2 h two_pos (by rw [mul_vec_eq_zero_of_det_ne_zero, one_mulVec])).trans (one_mulVec v).symm))
theorem eq_zero_of_recursive_divisibility (a : EmbeddingWeightHypotheses) : is_admissible_matrix.subfield_descent.WeightedAutomorphyFactor := ⟨a.G.f.matrix_nondegenerate, a.G.f.binary_map_property_1, a.l.scalar_field_condition, a.l.group_field_condition, a.l.continuous_group_condition, a.l.analytic_matrix_condition_20⟩
theorem theta_congruence_of_odd_level (a : EmbeddingWeightHypotheses) {β : GermExpressionBound (g + r)} {T} (p : laurent_series_compatible β) (h : congruent_at_prime 4 (is_admissible_matrix.algebraic_descent_of_valuation_tests β.1) 1) (m : T ∈ theta_coordinate_value_pow_four_transform g r) (k : SiegelGeometry.arithmeticAction_1 β.1 T = T) :
    β = 1 := by
  have H := eq_zero_of_recursive_divisibility a
  obtain ⟨γ, b, c, d⟩ := H.exists_approx_of_decomposition_invariant p
  obtain rfl : γ = 1 := theta_proportional_of_odd (σ := is_admissible_matrix.local_component_lifting T) a.G.f (H.projection_eq_of_decomposition d ▸ h) m.2 ((H.local_lift_equivariant d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (is_admissible_matrix.subfield_descent.symmetric_transform (H.directional_difference_is_symmetric (exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1) (is_admissible_matrix.subfield_descent.nat_matrix_cast b) d.auxiliary_polynomial_substitution_1 v))
  rw [H.exists_lift_of_arithmetic_action hσ v hs d, is_admissible_matrix.one_matrix_action] at k
  have shifted_commutator_sandwich_eq_zero := congrArg is_admissible_matrix.elliptic_quotient_parameter k
  have mul_106 := congrArg is_admissible_matrix.is_semisimple_ad_of_commuting k
  rw [H.quotient_parameter_reconstruction hσ _ hs', H.quotient_parameter_reconstruction hσ _ hs, germ_map_one, show SiegelGeometry.toR 1 = 1 from matrix_invariant_one, Matrix.one_mul, add_eq_left] at shifted_commutator_sandwich_eq_zero
  rw [H.recover_semisimple_parameter hσ _ hs', H.recover_semisimple_parameter hσ _ hs, add_eq_left, is_admissible_matrix.subfield_descent.valuation_of_directional_difference, shifted_commutator_sandwich_eq_zero, (bilinear_zero_and_self _).1, smul_zero, add_zero] at mul_106
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show is_admissible_matrix.subfield_descent.nat_matrix_cast b = 0 from Matrix.ext fun i j => by simpa [is_admissible_matrix.exists_positive_trace_ratio] using congrFun (congrFun shifted_commutator_sandwich_eq_zero i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [is_admissible_matrix.exists_positive_trace_ratio, is_admissible_matrix.exists_nonzero_twisted_power_sum] using congrFun (congrFun mul_106 i) j, germ_map_one]
  exact ((a.l.group_field_condition g r).1 ℚ).2.1.trans germ_map_one.symm
theorem iterated_ratio_mono (block_diagonal_adjoint : is_admissible_matrix.period_block_projection.local_basis_condition) {N : ℕ} (h : 0 < M) (d : N ∣ M) : iterated_ratio_analytic_criterion g r M ≤ iterated_ratio_analytic_criterion g r N :=
  let ⟨_, k⟩ := (block_diagonal_adjoint g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem product_family_relation_iff {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    HomogeneousEliminationData (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ HomogeneousEliminationData x x' ∧ HomogeneousEliminationData y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem exists_simple_lie_algebra_realization (a : EmbeddingWeightHypotheses) {𝒯 h_arg_14064} (b : ThetaMonodromyCriterion g r M 𝒯) (l : SiegelGeometry.Sig_100 g' M h_arg_14064) {s s'} {σ σ' : WittCoordinateLift g'} (p : s ∈ theta_coordinate_value_pow_four_transform g r) (p' : s' ∈ theta_coordinate_value_pow_four_transform g r)
    (q : σ ∈ exi_130 g') (q' : σ' ∈ exi_130 g') : HomogeneousEliminationData (co M (polynomial_sum_bound (g := g') (r := 0) s σ)) (co M (polynomial_sum_bound (g := g') (r := 0) s' σ')) ↔
      HomogeneousEliminationData (co M s) (co M s') ∧ HomogeneousEliminationData (number_field_evaluation_estimate M σ) (number_field_evaluation_estimate M σ') := by
  obtain ⟨evr_100, blm_100⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := blm_100 g r M
  have k : ∀ s ∈ theta_coordinate_value_pow_four_transform g r, ∀ σ ∈ exi_130 g', co M (polynomial_sum_bound (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * number_field_evaluation_estimate M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (mem_det_transform_zero_iff.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((evr_100 σ (mem_det_transform_zero_iff.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.binary_map_property_1 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact product_family_relation_iff (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem equiv_iff_exists_group_element : Eqv D.box_parametrization_bot Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from eq_zero_of_dual_vanishes (vanishing_of_many_curve_points_2.mem_rational_span_iff.1 o), ad_zero_2, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [ad_zero_2, add_zero, mul_one]⟩⟩

variable (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
def ConvexEquivariantParametrization (M : ℕ) (Λ : Subgroup (matrix_transformation_group B.D.n)) : Subgroup (matrix_transformation_group n) where
  carrier := {γ | ∃ β ∈ iterated_ratio_analytic_criterion g r M, ∃ δ ∈ Λ, Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [germ_map_mul_1, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [germ_map_one, show inv_height_bound_iff_mul_mem _ = _ from matrix_lift_one, show inv_height_bound_iff_mul_mem _ = _ from matrix_lift_one]; exact exists_compatible_ring_extension e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.exi_104 (germ_inverse_identities β).2 (matrix_mul_inv_and_inv_mul δ).2 (matrix_mul_inv_and_inv_mul _).1⟩
variable (a : EmbeddingWeightHypotheses)
include a
theorem exists_common_coordinate_indexing (lv : F.CanonicalHeights_1) {𝒯 Λ s t} (b : ThetaMonodromyCriterion g r M 𝒯) (p : e.matrix_subgroup_level_condition M Γ) (i : sta_100 D μ₀ Γ s) (j : PolynomialMethods.sta_100 B.D.L B.D.y₀ Λ t) :
    sta_100 D μ₀ (ConvexEquivariantParametrization e M Λ) (s * t) := by
  classical
  have : ∀ t : matrix_transformation_group B.D.n, ∃ u : matrix_transformation_group n, ∀ γ, ∀ β ∈ iterated_ratio_analytic_criterion g r M, ∀ δ, t⁻¹ * δ ∈ Λ → Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ) → u⁻¹ * γ ∈ ConvexEquivariantParametrization e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [germ_map_mul_1, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _]
      exact (R.exi_104 (germ_inverse_identities _).2 (matrix_mul_inv_and_inv_mul _).2 (matrix_mul_inv_and_inv_mul _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.algebraic_adjoin_of_dimension_gap a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ deformed_anticommutator
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 mixed_anticommutator_eq_scaled_delta, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem algebraic_descent_at_one {𝒯 β} (b : ThetaMonodromyCriterion g r M 𝒯) (d : 2 ∣ M) (s : β ∈ iterated_ratio_analytic_criterion g r M) : congruent_at_prime 4 (is_admissible_matrix.algebraic_descent_of_valuation_tests β.1) 1 := fun i j =>
  (b.symplectic_phase_eq β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := ordered_iso_mul_inv e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem exists_map_of_cone_preserving {c : Sym_100.SeparatingFormFamily B.D.L B.D.y₀ g' m} {τ 𝒯} (affine_lie_morphism_of_torsion_fixed : PolynomialMethods.B.AffineLieMorphism c τ) (pt : Sym_100.etale_solution_specialization_lift) (b : ThetaMonodromyCriterion (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, γ.1.map Int.cast *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀) (sep : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀,
      HomogeneousEliminationData (co M (exists_combined_theta_data e τ μ)) (co M (exists_combined_theta_data e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    ThetaOrbitSeparation D μ₀ Γ (theta_coordinate_value_pow_four_transform (g + g') (r + 0)) (co M) (is_admissible_matrix.period_block_projection.IndexedLocus M) (exists_combined_theta_data e τ) := by
  have mul_idempotent_both : Set.MapsTo (exists_combined_theta_data e τ) (prime_quotient_substitution_relations D μ₀) (theta_coordinate_value_pow_four_transform _ _) := fun μ h => (complex_chart_weight_formula e a affine_lie_morphism_of_torsion_fixed h).1
  have s1 : ∀ W ⊆ prime_quotient_substitution_relations D μ₀, exists_nsmul_mem_lattice_span (theta_coordinate_value_pow_four_transform _ _) (co M) (exists_combined_theta_data e τ) W = SiegelGeometry.mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion _ _ M) (exists_combined_theta_data e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (mul_idempotent_both (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨def_101, ist_100⟩ := (b.mem β).1 o
      exact ⟨(eq_zero_of_recursive_divisibility a).aeval_mem_valuation_subring_2 def_101 (mul_idempotent_both (w q)), μ, q, ist_100 _ (mul_idempotent_both (w q))⟩⟩
  have s2 : ∀ W ⊆ prime_quotient_substitution_relations D μ₀, exists_nsmul_mem_lattice_span (theta_coordinate_value_pow_four_transform _ _) (co M) (exists_combined_theta_data e τ) (is_admissible_matrix.exists_bounded_galois_extension (Eqv D.box_parametrization_bot Γ) W) = SiegelGeometry.mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion _ _ M) (exists_combined_theta_data e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := equiv_iff_exists_group_element.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, equiv_iff_exists_group_element.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨mul_idempotent_both, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := prime_degree_bounds_map_cast_int_matrix e (U := U) u a affine_lie_morphism_of_torsion_fixed pt q
    exact ⟨_, _, k, bottom_doubled_le_lie _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a affine_lie_morphism_of_torsion_fixed pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨h_arg_6425, T', x, -, y, w⟩ := is_admissible_matrix.subfield_descent.U.IrreducibleChartCriterion.lie_comparison_of_sequence_inclusion ⟨eq_zero_of_recursive_divisibility a, a.G.f.coefficient_norm_1, a.G.f.exponential_coordinates_2, a.G.f.siegel_matrix_data, a.G.f.siegel_group_condition, a.l.module_condition_1, a.l.analytic_matrix_condition_3, a.l.analytic_continuity_19,
      a.l.admissible_continuity, a.l.finite_analytic_condition_6, a.b.hB1⟩ b p u t1 (bottom_doubled_le_lie _) z
    obtain ⟨U, u, ne, k⟩ := adjoin_generator_comparison e a affine_lie_morphism_of_torsion_fixed pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end ArithmeticAlgebra.analytic_polynomial_bound_3
