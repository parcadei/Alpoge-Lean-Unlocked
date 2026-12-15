import P.CutOutInWeight_M80017

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.Ab
open Matrix finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding PadicInt finite_scale_index.IntegralExtensions.M
open SiegelGeometry (upper_half_plane_relation toR exists_derivation_over_algebraic_extension complex_of_rooted_direction_system power_series_order_ideal)
open E (Equ_100)
open IntegralExtensions (InvariantTensorStabilizer CompatibleLevelCorrespondences matrix_condition_quadratic_update)
open fib_100.coordinate_neighborhood (commute_or_bounded_common_multiple map_common_multiple fixed_pair_count)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y : complex_coordinate_condition D.n ℝ} {U V : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g}
  {σ σ' : InvariantTensorStabilizer} {a : transform_compatible D.n ℤ_[l]} {b b' : upper_half_plane_relation g ℤ_[l]} {k k' : Equ_100} (P : PadicComplexValuation l)

def weierstrass_invariants_and_torsion_mem (j : ℕ) : upper_half_plane_relation g ℤ_[l] →+* upper_half_plane_relation g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma weierstrass_data_injective (h : ∀ j, weierstrass_invariants_and_torsion_mem j b = weierstrass_invariants_and_torsion_mem j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma exists_difference_eq_prime_pow_smul {j : ℕ} (h : weierstrass_invariants_and_torsion_mem j b = weierstrass_invariants_and_torsion_mem j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def stabilizer_lift_compatibility (σ : InvariantTensorStabilizer) (τ : SiegelGeometry.WittCoordinateLift g) (b : upper_half_plane_relation g ℤ_[l]) : Prop :=
  ∃ v, SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ ∀ j, weierstrass_invariants_and_torsion_mem j b = SiegelGeometry.finite_place_chordal_distance_properties.pow_100 _ (v (l ^ j))
lemma exists_common_annihilating_polynomial {v} (m : SiegelGeometry.GaloisLevelCompatibility σ τ τ v) : ∃ b : upper_half_plane_relation g ℤ_[l], ∀ j, weierstrass_invariants_and_torsion_mem j b = SiegelGeometry.finite_place_chordal_distance_properties.pow_100 _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.cyclotomic_exponents_compatible _ _ weighted_derivative_sequence (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions)
include l1 exists_square_decomposition_of_quartic
lemma prime_power_coordinate_bound (h : stabilizer_lift_compatibility σ τ b) {v} (m : SiegelGeometry.GaloisLevelCompatibility σ τ τ v) (c : SiegelGeometry.congruent_at_prime 3 (v 3) 1) (j : ℕ) : weierstrass_invariants_and_torsion_mem j b = SiegelGeometry.finite_place_chordal_distance_properties.pow_100 _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (power_basis_eq_of_congruent l1 exists_square_decomposition_of_quartic m h.1 c h.2.1 weighted_derivative_sequence)
lemma hom (i : C.GeneratedFunctionAlgebra k y) (le : k ≤ k') (h : ∀ σ ∈ BoundedAnalyticChart k', ∃ v, SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1) :
    ∃ (a : BoundedAnalyticChart k' →* transform_compatible D.n ℤ_[l]) (b : BoundedAnalyticChart k' →* upper_half_plane_relation g ℤ_[l]), ∀ σ, CompatibleLevelCorrespondences C σ.1 y y (a σ) ∧ stabilizer_lift_compatibility σ.1 τ (b σ) := by
  choose a ha using fun σ : BoundedAnalyticChart k' => exists_compatible_level_endomorphism (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : BoundedAnalyticChart k' => h σ σ.2
  choose b hb using fun σ => exists_common_annihilating_polynomial (l := l) (v1 σ)
  have o := (SiegelGeometry.number_field_prime_condition_16.ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic g).2 1 τ (v1 1).src (.inl (SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.2 rfl))
  rw [(exists_square_decomposition_of_quartic g).1, show exists_derivation_over_algebraic_extension (1 : SiegelGeometry.GermExpressionBound g).1 = 1 from Matrix.map_one _ rfl rfl, ((exists_square_decomposition_of_quartic g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, compatible_level_correspondence_unique (ha 1) (by simpa [analytic_on_complex_ball.P.one_matrix_action] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    compatible_level_correspondence_unique (ha _) (compatible_correspondences_mul (ha σ') (ha σ))⟩, ⟨⟨b, weierstrass_data_injective fun j => (prime_power_coordinate_bound l1 exists_square_decomposition_of_quartic ⟨_, v1 1, v2 1, hb 1⟩ o (SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => weierstrass_data_injective fun j => (prime_power_coordinate_bound l1 exists_square_decomposition_of_quartic ⟨_, v1 _, v2 _, hb _⟩
        ((SiegelGeometry.number_field_prime_condition_16.ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.2 (by
          rw [map_mul, SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 (v2 σ), SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def automorphy_factor_norm_bounds : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma padic_image_mem (a : ℤ_[l]) : automorphy_factor_norm_bounds P a ∈ P.O := (P.int a).2 a.2
lemma matrix_comparison_of_valuative_condition (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma reduction_eq_of_congruent {N : ℕ} {x z : complex_coordinate_condition n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ is_integrally_closed_mv_polynomial_fin (ZMod N) x = is_integrally_closed_mv_polynomial_fin (ZMod N) z := fib_100.ResidueMatrixSubmodule.dvd_sub_iff_reduction_eq
omit hl in
lemma cast_mul_vec_2 (R : Type) [CommRing R] (A : transform_compatible n ℤ) (x : complex_coordinate_condition n ℤ) : is_integrally_closed_mv_polynomial_fin R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ is_integrally_closed_mv_polynomial_fin R x := map_matrix_mul_vec_1 _ A x
lemma dist_le_of_rare_residue_error {j : ℕ} {w : transform_compatible D.n ℤ} (h : pow_100 j a = sum_mul_vec_smul _ w) (x : complex_coordinate_condition D.n ℤ) : toZModPow j ∘ (a *ᵥ is_integrally_closed_mv_polynomial_fin ℤ_[l] x) = is_integrally_closed_mv_polynomial_fin _ (w *ᵥ x) := by
  rw [map_matrix_mul_vec_1, map_integer_coordinates, cast_mul_vec_2]
  exact congrArg (· *ᵥ _) h
lemma exists_valuation_residue_factorization {x z : complex_coordinate_condition n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma automorphy_factor_comp (a : transform_compatible n ℤ_[l]) (x : complex_coordinate_condition n ℤ) : a.map (automorphy_factor_norm_bounds P) *ᵥ is_integrally_closed_mv_polynomial_fin ℂ x = automorphy_factor_norm_bounds P ∘ (a *ᵥ is_integrally_closed_mv_polynomial_fin _ x) := by rw [map_matrix_mul_vec_1, map_integer_coordinates]; rfl
lemma completion_limit_of_lie_relations (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (t : D.ultrafilter_bounded U y) (m : CompatibleLevelCorrespondences C σ y y a) : exists_uniform_bound_of_small_sq_integral U ≤ (exists_uniform_bound_of_small_sq_integral U).comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_nsmul_mem_lattice_span U
  refine polynomial_embedding_mem.2 fun x hx => ?_
  have e : residue_factors_through_zmod Q *ᵥ a *ᵥ is_integrally_closed_mv_polynomial_fin ℤ_[l] x = a *ᵥ is_integrally_closed_mv_polynomial_fin ℤ_[l] x := exists_valuation_residue_factorization fun j => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := local_condition_of_not_dvd D C σ y w U m t _ (weighted_derivative_sequence (p := l) (j := j)) x hx
    rw [map_matrix_mul_vec_1, dist_le_of_rare_residue_error (r j), reduction_eq_of_congruent.1 determinant_product_equations_of_fintype, ← pow_100, integral_matrix_residue_bound]
    exact (cast_mul_vec_2 _ Q z).symm.trans (congrArg _ (definable_formula_exists_arrays z map_zeta_ratio_inv_action))
  change a.map (automorphy_factor_norm_bounds P) *ᵥ is_integrally_closed_mv_polynomial_fin ℂ x ∈ exists_uniform_bound_of_small_sq_integral U
  rw [automorphy_factor_comp, ← e, map_matrix_mul_vec_1, pi_eq_sum_univ' (automorphy_factor_norm_bounds P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← real_bound_of_theta_relations (Int.castRingHom ℂ), show (automorphy_factor_norm_bounds P).mapMatrix (residue_factors_through_zmod Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (automorphy_factor_norm_bounds P) _, ← map_matrix_mul_vec_1]
  exact polynomial_embedding_mem.1 le_rfl _ (bracket_quadratic_form_le _)
lemma adjoint_space_le_comap (t1 : polynomial_family_property_1) (m : CompatibleLevelCorrespondences C σ y y a) : exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)).comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine polynomial_embedding_mem.2 fun x hx => ?_
  change a.map (automorphy_factor_norm_bounds P) *ᵥ is_integrally_closed_mv_polynomial_fin ℂ x ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)
  rw [automorphy_factor_comp, show a *ᵥ is_integrally_closed_mv_polynomial_fin ℤ_[l] x = is_integrally_closed_mv_polynomial_fin ℤ_[l] x from exists_valuation_residue_factorization fun j => by
    rw [dist_le_of_rare_residue_error (r j), map_integer_coordinates]
    exact reduction_eq_of_congruent.1 fun i => t1 D C σ y w m' x (mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span hx.2) y (small_range_sequence_of_det (adjoin_root_mem_change_basis m).1).2.2) _ i weighted_derivative_sequence, map_integer_coordinates]
  exact polynomial_embedding_mem.1 le_rfl _ hx
lemma norm_bound_iff_reduction_eq {j : ℕ} {a b : transform_compatible n ℤ_[l]} : (∀ i i', ‖matrix_condition_quadratic_update a i i' - matrix_condition_quadratic_update b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ pow_100 j a = pow_100 j b := by
  rw [congruent_iff_norm_sub_le, _root_.zpow_neg, zpow_natCast]; rfl
lemma lie_residue_le_comap (s : σ ∈ BoundedAnalyticChart k) (m : CompatibleLevelCorrespondences C σ y y a) : lie_residual_commutes C k y P ≤ (lie_residual_commutes C k y P).comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = matrix_condition_quadratic_update G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := exists_inverse_conjugate_lattice m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (compatible_correspondences_mul (compatible_correspondences_mul m₁ (mk_iff.2 ⟨u, m', fun j => ((norm_bound_iff_reduction_eq (b := residue_factors_through_zmod _)).1 (t j)).trans (integral_matrix_residue_bound _)⟩)) m)
  have q : ∀ a b : transform_compatible D.n ℤ_[l], matrix_condition_quadratic_update (a * b) = matrix_condition_quadratic_update a * matrix_condition_quadratic_update b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have bracket_quadratic_form_le : matrix_condition_quadratic_update (1 : transform_compatible D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : matrix_condition_quadratic_update a * matrix_condition_quadratic_update a' = 1 := by rw [← q, e, bracket_quadratic_form_le]
  refine Submodule.subset_span ⟨w, _, matrix_condition_quadratic_update a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ BoundedAnalyticChart k from s') (inv_mem s)), m₂⟩,
    fun j => (norm_bound_iff_reduction_eq (b := residue_factors_through_zmod _)).2 ((r j).trans (integral_matrix_residue_bound _).symm), ⟨?_, ?_⟩, (map_matrix_mul_vec_1 P.j (matrix_condition_quadratic_update a) x).symm⟩
  · rw [← bracket_quadratic_form_le] at g1 ⊢
    exact norm_bound_iff_reduction_eq.2 (by rw [map_mul, map_mul, norm_bound_iff_reduction_eq.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (matrix_condition_quadratic_update a *ᵥ x) = matrix_condition_quadratic_update a * ad D.L ℚ_[l] x * matrix_condition_quadratic_update a' from (map_ad_intertwining Coe.ringHom (product_field_automorphism_of_compatible_levels m).2).adjoint_matrix_eq e' x]
  convert (g2.mul_left (matrix_condition_quadratic_update a)).mul_right (matrix_condition_quadratic_update a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show matrix_condition_quadratic_update (a * (G * a')) - 1 = matrix_condition_quadratic_update a * (matrix_condition_quadratic_update G - 1) * matrix_condition_quadratic_update a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma mem_sup_iff_sub_mem : exists_uniform_bound_of_small_sq_integral (U ⊔ V) = exists_uniform_bound_of_small_sq_integral U ⊔ exists_uniform_bound_of_small_sq_integral V := le_antisymm (linear_map_mem_of_span fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [perfect_field_map_add, block_coordinates_eq_real, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma the_104 (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (t1 : polynomial_family_property_1) (d : padic_operator_condition y U V) (s : σ ∈ BoundedAnalyticChart k) (m : CompatibleLevelCorrespondences C σ y y a) :
    is_semisimple_ad_of_commuting C k y P ⊔ exists_uniform_bound_of_small_sq_integral V ≤ (is_semisimple_ad_of_commuting C k y P ⊔ exists_uniform_bound_of_small_sq_integral V).comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin := by
  have exists_injective_matrix_extension : ∀ {A B : WeightedIrreducibilityBounds D.n ℂ}, A ≤ A.comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin → B ≤ B.comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (automorphy_factor_norm_bounds P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine exists_injective_matrix_extension ?_ (completion_limit_of_lie_relations P local_condition_of_not_dvd d.1.1 m)
  rw [is_semisimple_ad_of_commuting, ← d.2.2.1, mem_sup_iff_sub_mem]
  exact inf_le_inf (exists_injective_matrix_extension (completion_limit_of_lie_relations P local_condition_of_not_dvd d.1.1 m) (completion_limit_of_lie_relations P local_condition_of_not_dvd d.2.1 m)) (exists_injective_matrix_extension (lie_residue_le_comap P s m) (adjoint_space_le_comap P t1 m))
omit hl in
lemma exists_kernel_vector_or_bounded_multiplier {m : ℕ} (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∃ A, exists_derivation_over_algebraic_extension A = (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) : ∃ B : Fin D.n → upper_half_plane_relation g ℤ,
    (∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → exists_derivation_over_algebraic_extension (commute_or_bounded_common_multiple ℤ B a) = (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) ∧ ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, commute_or_bounded_common_multiple ℂ B x = (m : ℂ) • matrix_lattice_of_coprime_level ρ ℂ x := by
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_nsmul_mem_lattice_span U
  choose B hB using fun i => h _ (bracket_quadratic_form_le (Pi.single i 1))
  have e : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → exists_derivation_over_algebraic_extension (commute_or_bounded_common_multiple ℤ B a) = (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := fun a p => by
    rw [fib_100.coordinate_neighborhood.rational_coordinate_cast, ← congrArg (fun a => ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (definable_formula_exists_arrays a p), fib_100.int_mul_vec_cast_rat]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (fib_100.pairing_condition_of_abs_det_le Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, fib_100.coordinate_neighborhood.linear_combination_single_one, hB, fib_100.int_mul_vec_cast_rat, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = _ from real_bound_of_theta_relations (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (polynomial_embedding_mem (W := LinearMap.eqLocus (commute_or_bounded_common_multiple ℂ B) ((m : ℂ) • matrix_lattice_of_coprime_level ρ ℂ))).2 fun a p => ?_⟩
  change commute_or_bounded_common_multiple ℂ B _ = (m : ℂ) • matrix_lattice_of_coprime_level ρ ℂ _
  rw [is_integrally_closed_mv_polynomial_fin, ← map_common_multiple, ← is_integrally_closed_mv_polynomial_fin, ← complex_lift_reduction, complex_coordinates_of_rat, matrix_extension_rat_cast]
  ext i j
  simpa [exists_derivation_over_algebraic_extension] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma lie_map_preserves_pairing (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (t : D.ultrafilter_bounded U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∃ A, exists_derivation_over_algebraic_extension A = (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))
    (map_tensor_action_1 : CompatibleLevelCorrespondences C σ y y a) {u v} (mu : C.GaloisLevelCompatibility σ y y u) (hb : ∀ j, weierstrass_invariants_and_torsion_mem j b = SiegelGeometry.finite_place_chordal_distance_properties.pow_100 _ (v (l ^ j))) (integral_projection_criterion : FiltrationPairAgreement U ρ u v) :
    ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, b.map (automorphy_factor_norm_bounds P) * matrix_lattice_of_coprime_level ρ ℂ x = matrix_lattice_of_coprime_level ρ ℂ (a.map (automorphy_factor_norm_bounds P) *ᵥ x) * b.map (automorphy_factor_norm_bounds P) := fun x hx => by
  obtain ⟨B, evr_100, blm_100⟩ := exists_kernel_vector_or_bounded_multiplier h
  obtain ⟨d, d0, integral_projection_criterion⟩ := integral_projection_criterion
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← blm_100 x hx, ← smul_mul_assoc, ← blm_100 (a.map (automorphy_factor_norm_bounds P) *ᵥ x) (completion_limit_of_lie_relations P local_condition_of_not_dvd t map_tensor_action_1 hx)]
  refine (polynomial_embedding_mem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (automorphy_factor_norm_bounds P)) ∘ₗ commute_or_bounded_common_multiple ℂ B) (LinearMap.mulRight ℂ (b.map (automorphy_factor_norm_bounds P)) ∘ₗ
    commute_or_bounded_common_multiple ℂ B ∘ₗ (a.map (automorphy_factor_norm_bounds P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * commute_or_bounded_common_multiple _ B (is_integrally_closed_mv_polynomial_fin _ x)) = d • (commute_or_bounded_common_multiple _ B (a *ᵥ is_integrally_closed_mv_polynomial_fin _ x) * b) := (weierstrass_data_injective fun j => by
    have is_compatible_lie_extension := Nat.mul_pos d0 (weighted_derivative_sequence (p := l) (j := j))
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := local_condition_of_not_dvd D C σ y u U mu t _ is_compatible_lie_extension x hx
    have c : ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m • x) ∈ U ∧ exists_derivation_over_algebraic_extension (d • commute_or_bounded_common_multiple ℤ B x) = (d : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m • x)) := fun x p => by
      rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m • x) = (m : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x from funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], map_smul, ← evr_100 x p]
      exact ⟨U.smul_mem _ p, SiegelGeometry.number_field_prime_condition_16.rational_matrix_int_smul d _⟩
    have := SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 (integral_projection_criterion _ weighted_derivative_sequence _ _ _ _ (c x hx).1 (c z map_zeta_ratio_inv_action).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (determinant_product_equations_of_fintype i).mul_left m) (c x hx).2 (c z map_zeta_ratio_inv_action).2)
    have r : ∀ x, weierstrass_invariants_and_torsion_mem j (commute_or_bounded_common_multiple _ B x) = commute_or_bounded_common_multiple _ B (toZModPow (p := l) j ∘ x) := fun x => map_common_multiple _ x
    have r' : ∀ x, SiegelGeometry.finite_place_chordal_distance_properties.pow_100 (l ^ j) (commute_or_bounded_common_multiple _ B x) = commute_or_bounded_common_multiple _ B (is_integrally_closed_mv_polynomial_fin _ x) := fun x => map_common_multiple _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, map_integer_coordinates] at this ⊢
    rwa [dist_le_of_rare_residue_error (level_reduction_eq_of_congruence map_tensor_action_1 mu is_compatible_lie_extension (dvd_mul_left _ _) fib_100.conjugate_period_lattice_refl), reduction_eq_of_congruent.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (determinant_product_equations_of_fintype i)])
  replace e : b * commute_or_bounded_common_multiple _ B (is_integrally_closed_mv_polynomial_fin _ x) = commute_or_bounded_common_multiple _ B (a *ᵥ is_integrally_closed_mv_polynomial_fin _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (automorphy_factor_norm_bounds P) * commute_or_bounded_common_multiple ℂ B (is_integrally_closed_mv_polynomial_fin ℂ x) = commute_or_bounded_common_multiple ℂ B (a.map (automorphy_factor_norm_bounds P) *ᵥ is_integrally_closed_mv_polynomial_fin ℂ x) * b.map (automorphy_factor_norm_bounds P)
  rw [automorphy_factor_comp, ← map_integer_coordinates (automorphy_factor_norm_bounds P), ← map_common_multiple, ← map_common_multiple, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma vanishing_of_monomial_relations {M : Submodule ℤ_[l] (upper_half_plane_relation g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, weierstrass_invariants_and_torsion_mem j b = weierstrass_invariants_and_torsion_mem j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := upper_half_plane_relation g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := exists_difference_eq_prime_pow_smul e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def GermExpressionBound (t : ℕ) : Prop := SiegelGeometry.subalgebra_compatibility (ρ '' U) t ∧ ∀ A, exists_derivation_over_algebraic_extension A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ w = v N}, SiegelGeometry.congruent_at_prime N (t • A) B
lemma frobenius_semilinear_generation (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) {t : ℕ} (h : GermExpressionBound U ρ τ k t) {W : Submodule P.O (upper_half_plane_relation g ℂ)}
    (w : ∀ σ ∈ BoundedAnalyticChart k, ∀ v, SiegelGeometry.GaloisLevelCompatibility σ τ τ v → ∃ b, stabilizer_lift_compatibility σ τ b ∧ b.map (automorphy_factor_norm_bounds P) ∈ W) :
    ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, complex_matrix_condition_9 P.O (matrix_lattice_of_coprime_level ρ ℂ x) → (t : ℂ) • matrix_lattice_of_coprime_level ρ ℂ x ∈ W := fun x hx o => by
  let φ : upper_half_plane_relation g ℚ →ₗ[ℚ] power_series_order_ideal g × power_series_order_ideal g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_nsmul_mem_lattice_span (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (upper_half_plane_relation g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (automorphy_factor_norm_bounds P).mapMatrix, fun c b m => show (c • b).map (automorphy_factor_norm_bounds P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (automorphy_factor_norm_bounds P) c b (map_mul (automorphy_factor_norm_bounds P))) (W.smul_mem ⟨_, padic_image_mem P c⟩ m)⟩
  have r : ∀ j A, weierstrass_invariants_and_torsion_mem j ((Int.castRingHom ℤ_[l]).mapMatrix A) = SiegelGeometry.finite_place_chordal_distance_properties.pow_100 (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, exists_derivation_over_algebraic_extension A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := vanishing_of_monomial_relations fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (weighted_derivative_sequence (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (weierstrass_invariants_and_torsion_mem j).toAddMonoidHom).comap
        (SiegelGeometry.finite_place_chordal_distance_properties.pow_100 (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, prime_power_coordinate_bound l1 exists_square_decomposition_of_quartic p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (automorphy_factor_norm_bounds P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (automorphy_factor_norm_bounds P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : matrix_lattice_of_coprime_level ρ ℂ x = ∑ q : power_series_order_ideal g × power_series_order_ideal g, matrix_lattice_of_coprime_level ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := SiegelGeometry.number_field_prime_condition_16.exists_common_denominator_of_transcendental (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [exists_derivation_over_algebraic_extension] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (definable_formula_exists_arrays (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [complex_coordinates_of_rat, matrix_extension_rat_cast, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := bracket_quadratic_form_le (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [exists_derivation_over_algebraic_extension])⟩)

end finite_scale_index.BinaryPolynomial_1.Ab
