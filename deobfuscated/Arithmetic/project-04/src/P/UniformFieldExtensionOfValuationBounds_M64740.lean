import P.CompatibilityOfLocalConditions_M57935
import P.ExistsRingMapsWithNilpotentImages_M76575
set_option autoImplicit false

open MvPolynomial Set IntermediateField GT

namespace UniformBounds_1.FieldArithmetic_3

theorem uniform_field_extension_of_valuation_bounds (exists_monic_division_degree_bound : UniformBounds_1.tripotent_valuation_extension_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (sub : UniformBounds_1.parabolic_automorphism_condition) (affine_lie_morphism_of_torsion_fixed : UniformBounds_1.general_type_transfer_of_specialization) {k Ω R L ι ν μ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Field R] [Field L] [Finite ι] [Finite ν] [Finite μ] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L] [IsScalarTower k Ω R]
    (c : ι → Ω) (top : adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R) (witt_root_polynomial_bounds : adjoin Ω (range η) = ⊤)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (coordinate_values : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') coordinate_values) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval coordinate_values P = 0 → aeval x P = 0) → GeneralType_1 k (adjoin k (range (coordinate_values ∘ e))) → GeneralType_1 Ω R := by
  classical
  obtain ⟨Y, hY⟩ := PrimeToLevelCover.is_transcendence_basis_sum_elim η witt_root_polynomial_bounds
  obtain ⟨Z, int_109⟩ := PrimeToLevelCover.is_transcendence_basis_sum_elim c top
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  obtain ⟨s, s0, h⟩ := PrimeToLevelCover.pre c top ξ e η hη (Subtype.val : Y → μ) hY.1
  refine ⟨s, s0, fun c' L' _ _ coordinate_values s1 spec homogeneous_system_of_integral_extension gt => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h c' L' coordinate_values s1 spec homogeneous_system_of_integral_extension
  by_cases eq : ∀ i, c i = algebraMap k Ω (c' i)
  · obtain ⟨j, hj⟩ := PrimeToLevelCover.lift (coordinate_values ∘ e) η (h1 eq)
    exact sub k Ω R _ j gt (PrimeToLevelCover.fg_of_adjoin_ratios_eq_top witt_root_polynomial_bounds) (PrimeToLevelCover.hypersurface_bound_of_jacobian hY _ fun o => subset_adjoin _ _ (hj _))
  obtain ⟨A, a, transformed_component, map_tensor_action_1, a0, ia, hA⟩ := PrimeToLevelCover.exists_balanced_affine_rescaling c c' h0 (not_forall.1 eq)
  obtain ⟨h_loc_21430, t, i, d₀, legendre_parameter, va⟩ := exists_monic_division_degree_bound k Ω (PrimeToLevelCover.fg_of_adjoin_ratios_eq_top top) Z _ A a int_109 transformed_component map_tensor_action_1 a0 ia
  obtain ⟨O, lt, hO, N, U⟩ := h2 h_loc_21430 (fun x => legendre_parameter (A.algebraMap_mem x)) (hA h_loc_21430 legendre_parameter va)
  have d : is_valuation_minimal k O (Sum.elim (algebraMap Ω R ∘ t) fun j : Y => η j) (.inl i) :=
    ⟨PrimeToLevelCover.transcendence_under_algebraic_extension d₀.1 hY, lt _ d₀.2.1, U Z t i d₀.2.2⟩
  have definable_relation_of_terms : extension_valuation_condition k R := PrimeToLevelCover.fg_top_trans_1 (PrimeToLevelCover.fg_of_adjoin_ratios_eq_top top) (PrimeToLevelCover.fg_of_adjoin_ratios_eq_top witt_root_polynomial_bounds)
  obtain ⟨bounded_complexity_of_uniform_implication, quotient_valuation_subring, -, -, -, derivation_residue_set⟩ := dvd_of_frequently_pow_dvd k R definable_relation_of_terms (Z ⊕ Y) O _ _ d
  obtain ⟨S, _, _, φ, exists_injective_matrix_extension, lo, hc, ev⟩ := PrimeToLevelCover.exists_residue_specialization (σ := μ) bounded_complexity_of_uniform_implication.2
  obtain ⟨complexity_functional_splitting, residue_parameter_endomorphism⟩ := derivation_residue_set S φ (fun o => φ ⟨_, quotient_valuation_subring o.1⟩) exists_injective_matrix_extension lo hc fun o => ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := PrimeToLevelCover.lift (coordinate_values ∘ e) (fun m => φ ⟨η m, hO m⟩) fun P => (ev η hO P).trans (N P)
  refine affine_lie_morphism_of_torsion_fixed k Ω R S Z Y t _ i O φ (fun o => φ ⟨_, quotient_valuation_subring (.inl o.1)⟩) definable_relation_of_terms d₀.1 d exists_injective_matrix_extension lo hc (fun o => ⟨_, rfl⟩)
    (sub k _ S _ j gt (PrimeToLevelCover.fg_top_of_fg_base complexity_functional_splitting) (PrimeToLevelCover.hypersurface_bound_of_jacobian residue_parameter_endomorphism _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, quotient_valuation_subring (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, quotient_valuation_subring (.inl o.1)⟩) :=
      subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, quotient_valuation_subring (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hj o)

theorem finite_field_condition_of_valuation_lifts (exists_monic_division_degree_bound : UniformBounds_1.tripotent_valuation_extension_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (sub : UniformBounds_1.parabolic_automorphism_condition) (affine_lie_morphism_of_torsion_fixed : UniformBounds_1.general_type_transfer_of_specialization) : UniformBounds_1.local_compatibility_valuation_condition := by
  intro k _ _ _ L ι ν μ _ _ _ _ _ c ξ e
  obtain ⟨_, _, -⟩ := PrimeToLevelCover.exists_ring_maps_with_nilpotent_images (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
  obtain ⟨s, s0, h⟩ := uniform_field_extension_of_valuation_bounds exists_monic_division_degree_bound dvd_of_frequently_pow_dvd sub affine_lie_morphism_of_torsion_fixed (k := k) (L := L) _ (PrimeToLevelCover.gen c) ξ e _
    (PrimeToLevelCover.gen (k := adjoin k (range c)) (ξ ∘ e)) fun _ => rfl
  have mem : ∀ {σ M : Type} [Field M] [Algebra k M] (y : σ → M) (P : MvPolynomial σ k), P ∈ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing k y ↔ aeval y P = 0 :=
    fun _ _ => RingHom.mem_ker
  refine ⟨s, fun z => s0 ?_, fun c' L' _ _ coordinate_values s1 spec homogeneous_system_of_integral_extension gt => h c' L' coordinate_values (fun z => s1 ((mem _ _).2 z))
    (fun Q z => (mem _ Q).1 (spec ((mem _ Q).2 z)))
    (fun x hx P z => (mem _ P).1 (homogeneous_system_of_integral_extension x (fun Q m => (mem _ Q).2 (hx Q ((mem _ Q).1 m))) ((mem _ P).2 z))) gt⟩
  rw [← _root_.map_eq_zero (algebraMap (adjoin k (range c)) L), ← aeval_algebraMap_apply]
  exact (mem _ _).1 z

end UniformBounds_1.FieldArithmetic_3
