import P.DistLeOfRareResidueError_M23520

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.Ab
open Matrix finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding finite_scale_index.IntegralExtensions.M
open SiegelGeometry (upper_half_plane_relation exists_derivation_over_algebraic_extension power_series_order_ideal)
open E (Equ_100)
variable {g : ℕ} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y : complex_coordinate_condition D.n ℝ} {U V : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g} {k k' : Equ_100}
  {O : ValuationSubring ℂ}

lemma smooth_bilinear_compact_bound {M : Type} [AddCommGroup M] [Module ℂ M] (f : complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)) = 0) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, f a b = 0 := fun _ p b q =>
  linear_map_mem_of_span (W := LinearMap.ker (f.flip b)) (fun u m => linear_map_mem_of_span (W := LinearMap.ker (f (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)))) (h u m) q) p
lemma complexify_ad_mul_vec (u v : complex_coordinate_condition D.n ℚ) : ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad D.L ℚ u *ᵥ v)) := (complex_structure_intertwines_adjoint _ _).trans (congrArg block_mem_lie_algebra_iff (real_ad_rat u v))
lemma ad_vanishes_on_extended_subspaces (h : U ≤ D.exists_common_valuation_denominator V) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_120 D.L a (exists_uniform_bound_of_small_sq_integral V) := smooth_bilinear_compact_bound (mulVecBilin ℂ ℂ ∘ₗ matrix_to_derivation_polynomial D.L ℂ) fun u p v q =>
  (complexify_ad_mul_vec u v).trans (by rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 (h p) v q]; exact funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field])
lemma representation_ad_eq_commutator (r : Real D U ρ y τ) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∀ b ∈ exists_uniform_bound_of_small_sq_integral U, matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ a *ᵥ b) = matrix_lattice_of_coprime_level ρ ℂ a * matrix_lattice_of_coprime_level ρ ℂ b - matrix_lattice_of_coprime_level ρ ℂ b * matrix_lattice_of_coprime_level ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (smooth_bilinear_compact_bound ((mulVecBilin ℂ ℂ ∘ₗ matrix_to_derivation_polynomial D.L ℂ).compr₂ (matrix_lattice_of_coprime_level ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (matrix_lattice_of_coprime_level ρ ℂ) (matrix_lattice_of_coprime_level ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (matrix_lattice_of_coprime_level ρ ℂ) (matrix_lattice_of_coprime_level ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ _ *ᵥ _) = matrix_lattice_of_coprime_level ρ ℂ _ * matrix_lattice_of_coprime_level ρ ℂ _ - matrix_lattice_of_coprime_level ρ ℂ _ * matrix_lattice_of_coprime_level ρ ℂ _
      rw [complexify_ad_mul_vec, complex_coordinates_of_rat, complex_coordinates_of_rat, complex_coordinates_of_rat, matrix_extension_rat_cast, matrix_extension_rat_cast, matrix_extension_rat_cast, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma exists_unimodular_congr_lower_bound_of_diag (R : Type) [CommRing R] : scaled_mul_mem_filtration D.L R = (Int.castRingHom R).mapMatrix (scaled_mul_mem_filtration D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma ske_100 {u : complex_coordinate_condition D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) : ∀ z ∈ exists_uniform_bound_of_small_sq_integral V, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (linear_map_mem_of_span (W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℂ) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [exists_unimodular_congr_lower_bound_of_diag ℚ, exists_unimodular_congr_lower_bound_of_diag ℂ, mulVec, dotProduct, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma det_pairing_change_frame (x : complex_coordinate_condition D.n ℂ) : ((scaled_mul_mem_filtration D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (scaled_mul_mem_filtration D.L ℤ).adjugate *ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, exists_unimodular_congr_lower_bound_of_diag ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma exists_int_of_padic_cast_norms (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma exists_monic_division_degree_bound {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma scaled_killing_denominator_bound {N : ℕ} (h : D.subalgebra_compatibility V N) : EquivariantThetaMap D.L O ((scaled_mul_mem_filtration D.L ℤ).det.natAbs * N : ℕ) (exists_uniform_bound_of_small_sq_integral V) := fun x m o i => by
  have k : ∀ j, N * (scaled_mul_mem_filtration D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, evr_100, blm_100⟩ := h.2 (Pi.single j 1)
    have := ske_100 blm_100 x m
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) = Pi.single j (N : ℂ) - is_integrally_closed_mv_polynomial_fin ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, is_integrally_closed_mv_polynomial_fin, e], sub_dotProduct, single_dotProduct, sub_eq_zero, scaled_pairing_comm] at this
    exact this ▸ o _ (polynomial_embedding_mem.1 le_rfl b evr_100) fun i => intCast_mem O _
  have e : N * ((scaled_mul_mem_filtration D.L ℤ).det * x i) ∈ O := by
    rw [show (scaled_mul_mem_filtration D.L ℤ).det * x i = _ from congrFun (det_pairing_change_frame x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (scaled_mul_mem_filtration D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma exists_dual_coordinate_expansion {t : ℕ} (h : SiegelGeometry.subalgebra_compatibility (ρ '' U) t) {x} (m : x ∈ exists_uniform_bound_of_small_sq_integral U) (o : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, complex_matrix_condition_9 O (matrix_lattice_of_coprime_level ρ ℂ a) → (matrix_lattice_of_coprime_level ρ ℂ x * matrix_lattice_of_coprime_level ρ ℂ a).trace ∈ O)
    (i j : power_series_order_ideal g) : t * matrix_lattice_of_coprime_level ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • exists_derivation_over_algebraic_extension (single j i 1) - exists_derivation_over_algebraic_extension B).map (Rat.castHom ℂ) * matrix_lattice_of_coprime_level ρ ℂ x).trace = 0 :=
    linear_map_mem_of_span (W := LinearMap.ker (traceLinearMap (power_series_order_ideal g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • exists_derivation_over_algebraic_extension (single j i 1) - exists_derivation_over_algebraic_extension B).map (Rat.castHom ℂ)) ∘ₗ matrix_lattice_of_coprime_level ρ ℂ)) (fun v s => by
      change trace (_ * matrix_lattice_of_coprime_level ρ ℂ _) = 0
      rw [complex_coordinates_of_rat, matrix_extension_rat_cast]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)) = B.map (Int.cast : ℤ → ℂ) := by rw [complex_coordinates_of_rat, matrix_extension_rat_cast, e, fib_100.coordinate_neighborhood.map_rat_cast_int_matrix]
  rw [show ((t : ℚ) • exists_derivation_over_algebraic_extension (single j i 1) - exists_derivation_over_algebraic_extension B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [exists_derivation_over_algebraic_extension, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * matrix_lattice_of_coprime_level ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma exists_column_choice_for_det_product (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (t1 : polynomial_family_property_1) {l : ℕ} [Fact l.Prime] (P : PadicComplexValuation l) (i : C.GeneratedFunctionAlgebra k y) (le : k ≤ k')
    (d : padic_operator_condition y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∃ A, exists_derivation_over_algebraic_extension A = (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))
    (measure_estimate_of_continuous_graph : ∀ σ ∈ BoundedAnalyticChart k', ∃ u v, C.GaloisLevelCompatibility σ y y u ∧ SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ FiltrationPairAgreement U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ ∀ σ ∈ BoundedAnalyticChart k', ∃ v, SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ SiegelGeometry.congruent_at_prime N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (power_series_order_ideal g) c₀ P.O β U), d.finite_index_span_condition → EquivariantThetaMap D.L P.O ((c.factorial * β) ^ c) U)
    (bounded_polynomial_projection : IntegralSubspaceConditions D.L c₀ (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) (exists_uniform_bound_of_small_sq_integral V) (exists_uniform_bound_of_small_sq_integral U) (is_semisimple_ad_of_commuting C k y P)) {e} (tor : Gal_100 D.L P.O t (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) (is_semisimple_ad_of_commuting C k y P) e) (exi_145 : D.subalgebra_compatibility V N)
    (B : ℕ) : ∃ (H : Subgroup (BoundedAnalyticChart k')) (k₁ : Equ_100), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight_1 H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → CutOutInWeight_1 H k₂ →
      b ≤ B → GermExpressionBound U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (scaled_mul_mem_filtration D.L ℤ).det.natAbs * N ∣ β → EquivariantThetaMap D.L P.O ((c.factorial * β) ^ c) (exists_uniform_bound_of_small_sq_integral U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 exists_square_decomposition_of_quartic i le fun σ s => (measure_estimate_of_continuous_graph σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : BoundedAnalyticChart k' →* GL (Fin D.n) ℂ × GL (power_series_order_ideal g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (automorphy_factor_norm_bounds P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (automorphy_factor_norm_bounds P) :=
    ⟨((automorphy_factor_norm_bounds P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((automorphy_factor_norm_bounds P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (power_series_order_ideal g) ℂ)) (z : ℂ) => ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, complex_matrix_condition_9 P.O (matrix_lattice_of_coprime_level ρ ℂ x) →
    z • matrix_lattice_of_coprime_level ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (power_series_order_ideal g) ℂ)))
  have transport_cartan_weight : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩, exi_136⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, complex_matrix_condition_9 P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := matrix_comparison_of_valuative_condition P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (weighted_derivative_sequence (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => level_subgroup_of_matrix_and_polynomial _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' matrix_reduction_of_auxiliary_bounds bilinear_mem_shifted_stage sp d1 d2 d3 analytic_complexity_bound => lc β _ ⟨_, _, _, e, matrix_lattice_of_coprime_level ρ ℂ, Φ.range, bounded_polynomial_projection, ⟨tor.1, fun χ p q => exists_monic_division_degree_bound d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => exists_monic_division_degree_bound analytic_complexity_bound (scaled_killing_denominator_bound exi_145 x p q j)⟩, ⟨inj_on_complexification r.2.2.1, fun x p => ⟨representation_ad_eq_commutator r x p, fun o p' q => exists_monic_division_degree_bound d3 ?_,
        fun o p' q => exists_monic_division_degree_bound d2 (exists_dual_coordinate_expansion sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ ist_101 ite_101 ite_102 => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := exists_difference_eq_prime_pow_smul ((prime_power_coordinate_bound l1 exists_square_decomposition_of_quartic (h σ).2 v1 v2 j).trans ((SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 v3).trans ((map_one _).trans (map_one (weierstrass_invariants_and_torsion_mem j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (padic_image_mem P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := exists_kernel_vector_or_bounded_multiplier hm
    rw [show m * matrix_lattice_of_coprime_level ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, fib_100.coordinate_neighborhood.fixed_pair_count, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, integral_projection_criterion⟩ := measure_estimate_of_continuous_graph σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => padic_image_mem P _, fun _ _ => padic_image_mem P _, fun x p => ⟨completion_limit_of_lie_relations P local_condition_of_not_dvd r.1 (h σ).1 p, fun q => the_104 P local_condition_of_not_dvd t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, lie_map_preserves_pairing P local_condition_of_not_dvd r.1 m0 hm (h σ).1 u1 (prime_power_coordinate_bound l1 exists_square_decomposition_of_quartic (h σ).2 v1 v2) integral_projection_criterion x p⟩⟩
  have w : W Γ s := frobenius_semilinear_generation P l1 exists_square_decomposition_of_quartic sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, matrix_reduction_of_auxiliary_bounds.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine transport_cartan_weight Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => exi_136 Γ' ⟨ist_101, ite_101.trans (by simp), ite_102⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 bilinear_mem_shifted_stage, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ transport_cartan_weight _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ transport_cartan_weight _ _ z p.2)).elim]
lemma matrix_specialization_of_nonzero_coord {N M : ℕ} (h : D.subalgebra_compatibility U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : PadicComplexValuation l), EquivariantThetaMap D.L P.O M (exists_uniform_bound_of_small_sq_integral U)) :
    D.subalgebra_compatibility U M := ⟨M0, fun a => by
  obtain ⟨b, evr_100, blm_100⟩ := h.2 a
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ evr_100
  have o : ∀ x ∈ U, (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ is_compatible_lie_extension (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a), ← smul_sub, smul_dotProduct, blm_100 x p, smul_zero]
  choose z hz using fun i => exists_int_of_padic_cast_norms (((M : ℚ) • (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := ske_100 o x p
        rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) = is_integrally_closed_mv_polynomial_fin ℂ a - block_mem_lie_algebra_iff (cartier_operator_of_perfect_field ((N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, is_integrally_closed_mv_polynomial_fin],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) i = (M * b i : ℤ) / N by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma exists_integral_adjoint_separator (A : ℕ) {N : ℕ} (is_compatible_lie_extension : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd is_compatible_lie_extension ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def has_normalized_inverse_data (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (DedekindArithmetic_10 : 2 ≤ Y)
lemma has_normalized_inverse_data.mul (h : has_normalized_inverse_data Y x e) (h' : has_normalized_inverse_data Y x' e') : has_normalized_inverse_data Y (x * x') (e + e') := by
  rw [has_normalized_inverse_data, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma has_normalized_inverse_data.pow (h : has_normalized_inverse_data Y x e) (c : ℕ) : has_normalized_inverse_data Y (x ^ c) (e * c) := by rw [has_normalized_inverse_data, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma has_normalized_inverse_data.reindex_bounded_family (h : has_normalized_inverse_data Y x e) (l : x' ≤ x) : has_normalized_inverse_data Y x' e := (Nat.cast_le.2 l).trans h
include DedekindArithmetic_10
lemma has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations (x : ℕ) : has_normalized_inverse_data Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two DedekindArithmetic_10 x)
lemma has_normalized_inverse_data.exists_rescaled_parameter_bounds (h : has_normalized_inverse_data Y x e) : has_normalized_inverse_data Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans DedekindArithmetic_10)
  rw [has_normalized_inverse_data] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two DedekindArithmetic_10 2) (zero_le_one.trans this)]
lemma has_normalized_inverse_data.fin (x0 : 0 < x) (h : has_normalized_inverse_data (Y * 2 ^ x.primeFactors.card) x e) : has_normalized_inverse_data Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (exists_integral_adjoint_separator (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _) x.cast_nonneg)
  have := h.pow 2
  rw [has_normalized_inverse_data, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem valuation_bound_of_trace_nondegeneracy (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (base : SiegelGeometry.absolute_value_hypothesis) (a1 : SiegelGeometry.unlikely_intersection_height_bound_2) (pulled_back_operator_condition : SiegelGeometry.finite_place_chordal_distance_properties.integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (t1 : polynomial_family_property_1) (S : DerivationEmbeddingInvariance) : arithmetic_core_condition S := fun pl exists_injective_matrix_extension re sp lc local_condition_of_not_dvd eval_sum_smul_basis measure_estimate_of_continuous_graph ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension D
  obtain ⟨nat_matrix_to_real, re⟩ := re D
  obtain ⟨block_matrix_complexity_bound, eval_sum_smul_basis⟩ := eval_sum_smul_basis D
  obtain ⟨eq_zero_of_forall_lie_eq_zero, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose isa_101 measure_estimate_of_continuous_graph using measure_estimate_of_continuous_graph D
  choose cS sp using sp
  choose extension_set_of_finset lc using fun g => lc D.n D.L (power_series_order_ideal g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (nat_matrix_to_real + 1), Fin (isa_101 g + 1) => ((extension_set_of_finset p.2).factorial + (eq_zero_of_forall_lie_eq_zero + eq_zero_of_forall_lie_eq_zero + (1 + isa_101 p.1 +
    (cF + 2) * isa_101 p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (isa_101 p.1).factorial + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + block_matrix_complexity_bound))) * extension_set_of_finset p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (count_le_succ_height_mul_pi D U y d.2.1.1).1
  have exi_145 := Nat.find_spec ex
  have exi_136 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at exi_145 exi_136
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, exi_145, has_normalized_inverse_data.fin log_product_ratio_le_matrix_bound exi_145.1 ?_⟩
  obtain ⟨g₀, symmetric_shear_conjugation, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, measure_estimate_of_continuous_graph⟩ := measure_estimate_of_continuous_graph g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 exi_145
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := eval_sum_smul_basis y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, matrix_submodule_bound_combined⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_loc_14697, h_loc_18714, -, h_loc_17035⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace measure_estimate_of_continuous_graph : ∀ σ ∈ BoundedAnalyticChart k', ∃ u v, (S.C D).GaloisLevelCompatibility σ y y u ∧ SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ FiltrationPairAgreement U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := exists_compatible_level_endomorphism (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (measure_estimate_of_continuous_graph σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have exists_invariant_of_bounded_degree : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (measure_estimate_of_continuous_graph σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_injective_matrix_extension y i.1
  have lm : V ⊔ U ≤ D.subobject_of_weighted_submodule y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (BoundedAnalyticChart k')) (k₁ : Equ_100), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight_1 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : PadicComplexValuation l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeight_1 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        GermExpressionBound U ρ τ k₂ b → EquivariantThetaMap D.L P.O (((extension_set_of_finset g).factorial * (t * t' * b * (isa_101 g₀).factorial * ((scaled_mul_mem_filtration D.L ℤ).det.natAbs * N') : ℕ)) ^ extension_set_of_finset g)
          (exists_uniform_bound_of_small_sq_integral U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨evr_100, -, blm_100, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ Gal_100 D.L P.O t₁ (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) (is_semisimple_ad_of_commuting (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_loc_17035 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (matrix_submodule_bound_combined l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := exists_column_choice_for_det_product l1 exists_square_decomposition_of_quartic local_condition_of_not_dvd t1 P i le d u.re (Nat.factorial_ne_zero _) hm measure_estimate_of_continuous_graph
      (fun N => exists_finite_equivariant_algebra l1 exists_square_decomposition_of_quartic base a1 pulled_back_operator_condition c2 f1 (exists_invariant_of_bounded_degree _ le_rfl f)) (lc g P.O) ⟨⟨(mul_vec_eq_zero_of_det_ne_zero V U d).1, (mul_vec_eq_zero_of_det_ne_zero V U d).2.1, evr_100,
        inf_le_left.trans (by rw [← d.2.2.1, mem_sup_iff_sub_mem])⟩, ⟨fun a m b q => ad_vanishes_on_extended_subspaces inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, mem_sup_iff_sub_mem, mem_sup_iff_sub_mem, ← sup_assoc]), ad_vanishes_on_extended_subspaces d.2.2.2.1⟩, s2, blm_100⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data => h4 k₂ b _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', matrix_reduction_of_auxiliary_bounds, graded_family_intertwining⟩ := exists_cut_out_extension f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace graded_family_intertwining := graded_family_intertwining.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at graded_family_intertwining
  obtain ⟨b, evr_100, blm_100⟩ := sp g k₂ τ _ (exists_invariant_of_bounded_degree _ le' matrix_reduction_of_auxiliary_bounds.1) (ultrafilter_bounded_restriction l1 u.re) (restrict_representation_le_weighted_submodule count_le_succ_height_mul_pi u ((lie_normalizer_reduction_1 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace evr_100 := evr_100.trans (Nat.pow_le_pow_left (Nat.add_le_add_right graded_family_intertwining 2) _)
  have exi_122 := blm_100.1.1
  have d0 := (Int.natAbs_pos (a := (scaled_mul_mem_filtration D.L ℤ).det)).2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by rw [exists_unimodular_congr_lower_bound_of_diag ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have binary_component := le_mul_of_one_le_right (zero_le_two.trans log_product_ratio_le_matrix_bound) o
  have DedekindArithmetic_10 := log_product_ratio_le_matrix_bound.trans binary_component
  have exists_approximation_of_norm_lt : has_normalized_inverse_data _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans log_product_ratio_le_matrix_bound)).trans_eq (pow_one _).symm)
  have bp : ∀ a, has_normalized_inverse_data _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ exists_approximation_of_norm_lt.pow a :).reindex_bounded_family (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → has_normalized_inverse_data _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans log_product_ratio_le_matrix_bound) binary_component _)
  refine le_trans (has_normalized_inverse_data.reindex_bounded_family (((has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).reindex_bounded_family (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_loc_18714)).reindex_bounded_family (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).exists_rescaled_parameter_bounds DedekindArithmetic_10).pow _)).reindex_bounded_family dg).mul (bp _)).exists_rescaled_parameter_bounds DedekindArithmetic_10).pow _ |>.reindex_bounded_family evr_100)).mul
        (has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _) |>.mul ((has_normalized_inverse_data.algebraic_relation_of_cofinite_specializations DedekindArithmetic_10 _).mul (up power_growth_estimate_of_le_pow)))).pow _) (exi_136 _ (matrix_specialization_of_nonzero_coord exi_145 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans DedekindArithmetic_10) (hE ⟨⟨g₀, Nat.lt_succ_of_le symmetric_shear_conjugation⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨matrix_reduction_of_auxiliary_bounds.1, fun σ s => Subgroup.mem_iInf.1 (matrix_reduction_of_auxiliary_bounds.2 σ s) _⟩ evr_100 blm_100⟩

end finite_scale_index.BinaryPolynomial_1.Ab
