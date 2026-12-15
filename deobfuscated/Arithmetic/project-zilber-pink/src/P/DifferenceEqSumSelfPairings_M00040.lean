import P.FieldRangeLeOfRatiosGenerate_M97992
import P.IntermediateFieldOfPolynomialHypothese_M93307

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntermediateFieldArithmetic_1
open finite_scale_index finite_scale_index.InvariantOrthogonalityConditions finite_scale_index.InvariantOrthogonalityConditions.IntermediateFieldArithmetic_1 PolynomialMethods.K.IntermediateFieldArithmetic_1 NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance orbit_field_number_field (b : ℕ) : NumberField (exists_germ_in_orbit b) := {}
theorem normal_orbit_field (b : ℕ) : Normal ℚ (exists_germ_in_orbit b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(dependent_range_iff_algebraic h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance orbit_field_galois (b : ℕ) : @IsGalois ℚ _ (exists_germ_in_orbit b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (exists_germ_in_orbit b) _ DivisionRing.toRatAlgebra _ (normal_orbit_field b)
theorem exists_primitive_root_of_le (analytic_at_of_local_condition : l ≠ 0) (h : l ≤ b) : ∃ ζ : exists_germ_in_orbit b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l analytic_at_of_local_condition
  ⟨⟨_, dependence_mono ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero analytic_at_of_local_condition) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (exists_germ_in_orbit b).val) r Subtype.val_injective⟩
theorem totally_complex_of_four_le (h : 4 ≤ b) : IsTotallyComplex (exists_germ_in_orbit b) := (exists_primitive_root_of_le four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem arithmetic_function_family_blocks (h : 4 ≤ b) : K.IntermediateFieldArithmetic_1.Ari_100 b 6 (finrank ℚ (exists_germ_in_orbit b)) ∧ K.IntermediateFieldArithmetic_1.Ari_100 b 151 (combine_algebra_blocks (exists_germ_in_orbit b)) := by
  have := (exists_quartic_duplication_matrix K.box_parametrization_principle.arithmetic_valuation_condition_holds h (finite_dependent_elements b).toFinset fun z => (finite_dependent_elements b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.IntermediateFieldArithmetic_1.Ari_100 b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).reindex_bounded_family (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem mem_transport_of_congruent {i j c x : ℕ} (h : K.IntermediateFieldArithmetic_1.Ari_100 b j c) (k : K.IntermediateFieldArithmetic_1.Ari_100 c i x) : K.IntermediateFieldArithmetic_1.Ari_100 b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem map_coefficients_of_algebra_compatibility (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.IntermediateFieldArithmetic_1.Ari_100 b (700 * e) b' ∧ ∃ i φ, MonomialPhaseOperator (LocalAutomorphismCompatibility (exists_germ_in_orbit b) b) (LocalAutomorphismCompatibility (exists_germ_in_orbit b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, monomial_phase_operator_id subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have antilinear_part_eq := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := exists_primitive_root_of_le p.ne_zero lb
    have := totally_complex_of_four_le h
    obtain ⟨d, m⟩ := arithmetic_function_family_blocks h
    have o : K.IntermediateFieldArithmetic_1.Ari_100 b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.reindex_bounded_family lb))).add ((((((m.mul (o.add m).factorial_mem_prime_of_log_norm_bound).add (o.reindex_bounded_family (b := 1) (by omega))).pow (o.reindex_bounded_family lb)).pow d)).mul (d.pow d))
    generalize hc : b + combine_algebra_blocks (exists_germ_in_orbit b) + _ + _ = c at t
    obtain ⟨i, φ, dot_product_singleton_words⟩ := cyclotomic_embedding_bound (K := exists_germ_in_orbit c) (n := b + combine_algebra_blocks (exists_germ_in_orbit b)) (k := k) (inclusion (valuation_interval_bound (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : exists_germ_in_orbit b) : ℂ) p.pos
        obtain ⟨m1, dot_product_singleton_words⟩ := exists_map_of_cone_preserving γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, dependence_mono ⟨expand ℤ l (minpoly ℤ (γ : exists_germ_in_orbit b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((exists_germ_in_orbit b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(dot_product_singleton_words _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, ad_cube_apply_eq_ad_apply⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (mem_transport_of_congruent t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((monomial_phase_operator_id (local_automorphism_compatibility_mono (by omega))).comp dot_product_singleton_words).comp (monomial_phase_operator_id (local_automorphism_compatibility_mono (by omega)))).comp ad_cube_apply_eq_ad_apply⟩

theorem difference_eq_sum_self_pairings (g : GradedFractionGenerators F) : power_series_local_valuation_condition F := by
  intro R L _ _ m exi_138 le z mem_theta_addition_law_iff p q lt V _ h s w transport_cartan_weight exists_uniform_valuation_bound_of_is_algebraic
  have exi_138 : 65536 ≤ R := exi_138
  obtain ⟨e, e0, e1, k⟩ := prime_of_automorphism_compatibility L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := exists_germ_in_orbit (R + e)) (n := R + e) (k := k) (inclusion (le.trans (valuation_interval_bound (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, dot_product_singleton_words⟩ := map_coefficients_of_algebra_compatibility e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := arithmetic_function_family_blocks (b := R) (by omega)
  obtain ⟨d', n'⟩ := finrank_and_complexity_mono_of_embedding (inclusion le).toRingHom
  have o : K.IntermediateFieldArithmetic_1.Ari_100 R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.reindex_bounded_family mem_theta_addition_law_iff).pow (d.reindex_bounded_family d')).mul ((o.reindex_bounded_family (b := 2) (by omega)).pow ((n.reindex_bounded_family n').factorial_mem_prime_of_log_norm_bound.pow (d.reindex_bounded_family d')))).reindex_bounded_family e1
  have y := (o.add ((o.reindex_bounded_family (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((mem_transport_of_congruent (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.image_mem_of_dual_frames (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp dot_product_singleton_words) q (u.trans_lt lt) (abs_norm_eq_prime (exists_germ_in_orbit b).val.toRingHom q ⟨V, h⟩ fun a => weight_splitting_restrict s u a a.2)
    ⟨w, transport_cartan_weight.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le exists_uniform_valuation_bound_of_is_algebraic)))⟩ exists_uniform_valuation_bound_of_is_algebraic

theorem tor (g : GradedFractionGenerators F) (partial_derivative_relations : repeated_block_matrix F) : rational_box_arithmetic_condition (mem_succ_of_bounded_iteration F) := by
  intro D c 𝔱 m R definable_vector_combination z mem_theta_addition_law_iff p q lt V h _ s
  obtain ⟨e, al, he⟩ := partial_derivative_relations D c 𝔱 R definable_vector_combination
  have ch := g.exi_103 definable_vector_combination.1.1
  have n := definable_vector_combination.1.2.1.1
  have := totally_complex_of_four_le (b := F R) (by omega)
  let j := (exists_germ_in_orbit (F R)).val.toRingHom
  have ii : ∀ {a} {x : exists_germ_in_orbit (F R)}, is_dependent_over_set a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (K.P.dependent_map j k)).2.2.2.2.1
  have exi_145 : ∀ {x : exists_germ_in_orbit (F R)}, is_dependent_over_set (F R) x.1 → is_dependent_over_set (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have mixed_anticommutator_eq_scaled_delta := g.factorial_mem_prime_of_log_norm_bound (F (F (F R))) le_rfl
  have y2 := g.mul _ mixed_anticommutator_eq_scaled_delta mixed_anticommutator_eq_scaled_delta
  have h_le_4472 := g.mul _ (show m ≤ _ by omega) y2
  refine adjoint_eigenvector_criterion definable_vector_combination.2.1 z e he j (.of fun a i => ⟨e i a, dependence_mono (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (principal_prime_valuation_criterion j q h (fun v => difference_eq_sum_self_pairings g _ (exists_germ_in_orbit (F R)) _ (show 65536 ≤ _ by omega) (valuation_interval_bound (by omega)) (by positivity) h_le_4472 p q (by omega) V h h
      (weight_splitting_restrict s (by omega)) _ v.isMaximal) (fun a => weight_splitting_restrict s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.siegel_arithmetic_action_mul ((exi_145 (al i a)).up (by omega)) (g.inst_matrix_inverse_regularity (fun a i => exi_145 (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : exists_germ_in_orbit (F R), is_dependent_over_set (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, exi_145 a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, valuation_eq_one_of_dependent (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ AckermannBounds_1.exists_int_eq_coordinate (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.factorial_mem_prime_of_log_norm_bound _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact valuation_eq_one_of_dependent (K.P.dependent_map j (g.dependent_sub (K.P.dependent_map (σ : exists_germ_in_orbit (F R) →+* exists_germ_in_orbit (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end PolynomialMethods.M.IntermediateFieldArithmetic_1
