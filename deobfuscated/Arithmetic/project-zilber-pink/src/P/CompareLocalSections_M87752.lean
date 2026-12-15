import P.CompareLocalSections_M87842
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.FieldPolynomialOfContinuity_M76979
import P.IdealConditionOfValuationAndPrime_M88269
import P.MemGrowthSubalgebraOfGeneratingSystem_M75325
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : transform_compatible n A}
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N : ℕ} {κ : transform_compatible D.n (EventuallyRingHom p)} {A B : Type} [CommRing A] [CommRing B]
variable (e) in
structure AdicLiftingHypotheses : Prop extends AdicRelationLifting e where
  W : AdicLiftingConditions p e.H e.μ ⊤
  tendsto_of_completion_fixed : modular_matrix_condition_9
  symmetric_transform_components : local_coefficient_scale_condition (rfl : prime_ideal_comparison_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e
  of_lifted_pair : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : transform_compatible _ B), comm_ring_condition p B → Lift p φ → nat_comm_ring_condition p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G') → ∃ Z, wit_100 e.H e.μ ⊤ Z ∧ RingBifiltration e.H e.μ (ex e.H ((p : B) • Z) * coordinate_bounds_double_dim φ G Γ N)
  analytic_at_orbit_coordinates : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : BasePointFreeForms m e.W →+* BasePointFreeForms m e.W) G₁ group_eq Γ, is_frobenius_lift p φ ψ →
    PowerSeriesIntegralModel p e.H e.μ ⊤ ψ G G' γ G₁ group_eq Γ → Pair p e.H e.μ ⊤ ψ N G₁ group_eq Γ
theorem local_coefficient_comparison (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) AdicRelationLifting) (W : local_coefficient_adic_lifting) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (cp : modular_matrix_condition_9) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 11)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) AdicLiftingHypotheses := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (k.eve_100 (W.eve_100 (local_coefficient_condition.eve_100 (ideal_condition_of_valuation_and_prime W zero_free_polydisc_iff_ring_bifiltration) ((weighted_basis_bound_transfer_1 field_polynomial_of_continuity).eve_100 (weighted_basis_bound_transfer_1 (ring_condition_of_prime_ideal_1 zero_free_polydisc_iff_ring_bifiltration)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.ad_mul_vec_decomposition a).2.2 m ψ _ _ _ w b).1⟩)
namespace AdicLiftingHypotheses
open finite_scale_index.RankedValueSpace.BoundedLieFiltration.AdicMatrixLiftingHypotheses
variable (J : AdicLiftingHypotheses e)
include J
theorem compatible_lie_congruences_unique {b h G G'} (w : e.CompatibleLieCongruences ⊤ b h G) (w' : e.CompatibleLieCongruences ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.preserves_sum_symplectic_forms w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem compare_local_sections (ok : LaurentSeriesSpecialization e) (c : L.Coprime p) {a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ exists_subgroup_matrix_decomposition D p 3) {j : e.W →+* A} {φ : A →+* A} (t : bounded_correction_condition e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : comm_ring_condition p B) (l : Lift p ψ) (s : IsSaturated_1 p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (map_ring_bifiltration_exp_mul_exp : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (exists_open_root_multiplicity_bound e.H e.μ G)) (u' : IsUnit (exists_open_root_multiplicity_bound e.H e.μ G')) (F : matrix_endomorphism_condition a ψ G x k)
    (F' : matrix_endomorphism_condition a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : ValuationPreservingRealization a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * coordinate_bounds_double_dim ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    ValuationPreservingRealization a a' N κ i x x' (k'⁻¹ * coordinate_bounds_double_dim ψ G Γ N * k) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, G₁, b, c₁⟩ := filtered_condition_iff.1 F
  obtain ⟨k1', ad_inclusion_eq, group_eq, b', c₁'⟩ := filtered_condition_iff.1 F'
  have E := J.g_of_lefschetz_and_symmetric_operators P
  have q := E.pair_double pr
  obtain ⟨Z, z, f⟩ := J.of_lifted_pair B ψ N G G' Γ P l (fun v d => s v (power_series_ring_condition t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * coordinate_bounds_double_dim ψ G Γ N * k) P.1 (exists_section_derivative_matrix P) k1' ad_inclusion_eq z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries k1'), ← mul_assoc]; exact exists_leibniz_correction f mul_106)
  exact J.symmetric_transform_components ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ group_eq _ Y P l s bi f1 f2 map_ring_bifiltration_exp_mul_exp b b'
    (is_unit_of_root_bound E.w P c₁ (J.differential_bound_of_compatible ha P l b) (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero) mul_106 u) ⟨⟨J.differential_bound_of_compatible ha P l b, J.differential_bound_of_compatible ha' P l b'⟩, padic_subfield_mul_transform (eval_fixed_of_mem k1') q.up shifted_commutator_sandwich_eq_zero,
      coeff_mul_sub_extremes_mem c₁ (coeff_mul_sub_extremes_mem q.adjoint_commutator_estimate (continuous_at_period_matrix c₁' (analytic_at_det_of_entries k1')))⟩ y g h
theorem affine_relation_comparison {a : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : BoundedProductRing e.toLoc) {φ₂ : BasePointFreeForms 2 e.W →+* BasePointFreeForms 2 e.W} (w : is_frobenius_lift p e.valuation_ring_endomorphism φ₂)
    {affine_relation_system_and : BasePointFreeForms 2 e.W →+* BasePointFreeForms 1 e.W} (h1 : r.φ₁.comp affine_relation_system_and = affine_relation_system_and.comp φ₂) (h2 : constantCoeff.comp affine_relation_system_and = constantCoeff) {G f k}
    (wn : differential_family_bound p e.H e.μ ⊤ G) (F : matrix_endomorphism_condition a r.φ₁ (G.map affine_relation_system_and) f k) : ∃ f₂ k₂, matrix_endomorphism_condition a φ₂ G f₂ k₂ ∧ affine_relation_system_and.comp f₂ = f ∧ k₂.map affine_relation_system_and = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := MonotoneOrbitBounds.affine_relations_of_lift e ha l₀
  have fixed_subfield := invariant_family_map F constantCoeff (constant_coeff_commutes_with_lift r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.invariant_siegel_family_of_exp_action o J.prime_ideal_criterion w wn (by rw [← h2]; exact fixed_subfield)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.invariant_siegel_family_of_exp_action o J.prime_ideal_criterion r.exists_uniform_valuation_bound_of_is_algebraic.1 (eventually_comap_eq wn affine_relation_system_and) fixed_subfield).unique (y₁ := (affine_relation_system_and.comp f₂, k₂.map affine_relation_system_and))
    (y₂ := (f, k)) ⟨invariant_family_map F₂ affine_relation_system_and h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end AdicLiftingHypotheses
set_option maxHeartbeats 1000000 in
theorem local_coefficient_condition_restrict (J : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 11)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) AdicLiftingHypotheses) (two : matrix_ideal_lifting_property) : prime_differential_generation := finite_scale_index.RankedValueSpace.bounded_product_condition.up ( (J.eve_100 (local_coefficient_bound_1 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, h_arg_12012, δ, v, v', t', -, h_loc_9566, o, o'⟩ := id k₂
  obtain rfl := J.compatible_lie_congruences_unique w v
  obtain rfl := J.compatible_lie_congruences_unique w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.preserves_sum_symplectic_forms w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, affine_relation_system_and, pj, β, w₂, st, exi_122, bounded_constant, h_le_2240, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := polynomial_matrix_induction_step J.ad_mul_vec_decomposition.1 hx ar h_loc_9566
  have p₂ := J.analytic_at_orbit_coordinates _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.prime_ideal_criterion p 2 _ _ J.W.hp.1 J.ad_mul_vec_decomposition J.has_lift
  obtain ⟨h_ne_99, φ', -, f1, f2⟩ := (J.prime_ideal_criterion p 0 _ _ J.W.hp.1 r.matrix_bound_of_embedding_weights.1 r.matrix_bound_of_embedding_weights.2.1).2.2.2.2.2.2.2
  rw [base_change_compatibility_map] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, h_le_5680, h_arg_8844, u, s₁, rfl, map_ring_bifiltration_exp_mul_exp, i₂⟩ := exists_common_ring_extension_1 J.tendsto_of_completion_fixed J.W.hp.1 P₂.1 (l₂ _ w₂) (exists_open_root_multiplicity_bound e.H e.μ S * exists_open_root_multiplicity_bound e.H e.μ S')
    h_ne_99 st (h_le_2240 φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun exi_122 _).symm ▸ (by
      rw [map_mul]; exact (is_unit_of_not_dvd_1 n).mul (is_unit_of_not_dvd_1 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.matrix_bound_of_embedding_weights.1 (r.ι.comp (affine_relation_system_and 1))
    (by rw [map_mul]; exact (is_unit_of_not_dvd_1 o).mul (is_unit_of_not_dvd_1 o'))
  rw [map_mul, IsUnit.mul_iff, ← base_change_compatibility_map, ← base_change_compatibility_map] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, transcendence_basis_specialization_step⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.affine_relation_comparison ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.affine_relation_comparison ha' r w₂ (hx 0).1 (hx 0).2.1 (eventually_comap_eq p₂.wn.2 (φ₂ ^ N)) ((map_iterate_commute (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (affine_relation_system_and 1) = constantCoeff.comp (affine_relation_system_and 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : BasePointFreeForms 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * coordinate_bounds_double_dim χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * coordinate_bounds_double_dim φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, coordinate_bounds_map q, map_weighted_eval_sum_iff (analytic_at_det_of_entries (filtered_condition_iff.1 F₃).1)]
  have h_le_5680 := valuation_preserving_realization_map (J.compare_local_sections ok (c.pow_left 2) ha ha' (K.mul_mem_matrix_set m' (K.inv_mem_matrix_set J.binary_cubic_covariant_holds m)) (matrix_bound_of_embedding_weights r) (i := i.comp C) PB h_le_5680 s₁ (RingHom.ext bounded_constant)
    f1 f2 map_ring_bifiltration_exp_mul_exp (exists_vector_pair_of_map p₂ h_arg_8844) u.1 u.2 (matrix_endomorphism_map F₂ i h_arg_8844) (map_iterate_commute h_arg_8844 N S' ▸ matrix_endomorphism_map F₃ i h_arg_8844) (by
      rw [g _ i ψ h_arg_8844]
      have : ValuationPreservingRealization a a' N _ _ ((r.ι.comp (affine_relation_system_and 0)).comp f) ((r.ι.comp (affine_relation_system_and 0)).comp f') (Matrix.map _ (r.ι.comp (affine_relation_system_and 0))) :=
        (congrArg (power_series_matrix_condition a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp transcendence_basis_specialization_step
      rw [← exi_122] at this
      exact this)) β₂
  rw [g _ i ψ h_arg_8844] at h_le_5680
  replace h_le_5680 : ValuationPreservingRealization a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := h_le_5680
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at h_le_5680
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (affine_relation_system_and 1).comp f, k.map (affine_relation_system_and 1), (affine_relation_system_and 1).comp f', k'.map (affine_relation_system_and 1), rfl, rfl,
    ⟨matrix_endomorphism_map F₂ _ (hx 1).1, (congrArg (fun τ : BasePointFreeForms 2 e.W →+* e.W => DifferentialWeierstrassCoordinates a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨map_iterate_commute (hx 1).1 N S' ▸ matrix_endomorphism_map F₃ _ (hx 1).1, (congrArg (fun τ : BasePointFreeForms 2 e.W →+* e.W => DifferentialWeierstrassCoordinates a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (power_series_matrix_condition a a' r N _ ((affine_relation_system_and 1).comp f) ((affine_relation_system_and 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_le_5680⟩)
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
