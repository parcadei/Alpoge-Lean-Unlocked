import P.HomogeneousRelationOfGradedVanishing_M28702

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Z.Ari_100
open Matrix finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100 IntermediateField Module NumberField
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {M : ℕ} {D : IsHypersurfacePresentation}

theorem valuation_nat_cast_eq_one_of_not_dvd (O : ValuationSubring ℂ) {p N : ℕ} (h : p.Coprime N) (v : O.valuation (p : ℂ) < 1) : O.valuation (N : ℂ) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (u : ℂ), O.valuation u < 1 → O.valuation (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt s)
  refine (O.valuation.map_add_lt (k a _ v) (k b _ w)).ne ?_
  rw [show (a : ℂ) * p + b * N = 1 by exact_mod_cast e, map_one]
theorem exists_theta_addition_numerator (D : IsHypersurfacePresentation) (M0 : 0 < M) : ∃ Δ : Finset (matrix_transformation_group D.n), ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ δ ∈ Δ, δ ∈ D.norm_kronecker_eq_mul 3 ∧ γ * δ⁻¹ ∈ D.norm_kronecker_eq_mul M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : transform_compatible D.n (ZMod M)) (h : ∃ γ ∈ D.norm_kronecker_eq_mul 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨(Set.finite_range r).toFinset, fun γ g => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, r1 _ ⟨γ, g, rfl⟩,
    (mem_congruence_image_iff g (r1 _ ⟨γ, g, rfl⟩)).2 (local_conjugacy_of_period_lattice.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem weight_pairing_invariant (C : D.LevelIndexedCoordinateFamily) {a : ℕ} {𝒜 : Fin a → transform_compatible D.n ℚ} (L : Sig_100 M 𝒜) {γ x} (g : γ ∈ D.norm_kronecker_eq_mul M) (m : x ∈ D.X) (c₀) :
    weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ x) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x := by
  funext j
  rcases j with j | ⟨i, s, t⟩
  · exact ratio_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action (C.base M L.1 (prime_power_modulus_comparison L)).1 g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  have := ratio_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action (def_100 C) d (mul_vec_apply_mem_subring (L.2.1.choose_spec.2 i).1.1 m)) s t
  rw [← eval_mul_arithmetic_action, ← paired_matrix_action_mul, ← e, paired_matrix_action_mul, eval_mul_arithmetic_action] at this
  exact this
theorem exists_fixed_coordinate_algebra (σ : ℂ ≃+* ℂ) : ∃ F : Equ_100, ∀ a, a ∈ F ↔ σ a = a :=
  ⟨(RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q, fun _ => Iff.rfl⟩
theorem exists_exponential_counting_parameters (A : ℝ) (B e : ℕ) : ∃ c : ℕ, ∀ (d d' : ℕ) (l R : ℝ), 0 ≤ A → 0 ≤ R → 0 < d' → d' ≤ d * B → l ≤ d' ^ e * (R + A) →
    l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A + B + 1) one_lt_two
  refine ⟨(m + 1) * e + (m + 1) + 1, fun d d' l R exists_preimage_of_mem_degree_zero local_pair_relation d0 h h' => ?_⟩
  have d1 : (1 : ℝ) ≤ d' := Nat.one_le_cast.2 d0
  have h1 : (d' : ℝ) ≤ d * B := by exact_mod_cast h
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = d + 2 := ⟨_, rfl⟩
  have DedekindArithmetic_10 : 2 ≤ Y := hY ▸ le_add_of_nonneg_left d.cast_nonneg
  have h2 := hm.le.trans (pow_le_pow_left₀ zero_le_two DedekindArithmetic_10 m)
  have h3 : (d' : ℝ) ≤ Y ^ (m + 1) := h1.trans ((mul_le_mul (by linarith) (by linarith) constantZero_1 (by linarith)).trans (pow_succ' Y m).ge)
  have h4 : A + 1 ≤ Y ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by linarith) h3 e
  have abv_100 : 1 ≤ (Y ^ (m + 1)) ^ e := one_le_pow₀ (by linarith)
  rw [← hY, pow_succ, pow_add, pow_mul]
  generalize (Y ^ (m + 1)) ^ e = U at h5 abv_100
  generalize Y ^ (m + 1) = V at h3 h4
  have h7 : l ≤ U * (V * (R + 1)) := h'.trans (mul_le_mul h5 (by nlinarith) (by linarith) (by linarith))
  have h_loc_9582 : V ≤ V * (R + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_loc_102 : V * (R + 1) ≤ U * (V * (R + 1)) := le_mul_of_one_le_left (by linarith) abv_100
  have hlo_156 : l / d' ≤ U * (V * (R + 1)) := (div_le_div_of_nonneg_right h7 (by linarith)).trans (div_le_self (by linarith) d1)
  have := mul_le_mul_of_nonneg_right DedekindArithmetic_10 (show 0 ≤ U * (V * (R + 1)) by linarith)
  linarith

theorem derivation_of_leibniz_1 (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (van_200 : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (r2 : prime_dvd_discr_of_nontrivial_action) (ga : number_field_prime_condition_16) (fr : theta_congruence_up_to_sign) : theta_integrality_condition := by
  intro D C M a 𝒜 L
  classical
  have lie_word_functional_list := prime_power_modulus_comparison L
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := fr D C M L.1 lie_word_functional_list
  obtain ⟨Δ, hΔ⟩ := exists_theta_addition_numerator D L.1
  obtain ⟨e, he⟩ := van_200
  haveI := adjoin.finiteDimensional (C.base M L.1 lie_word_functional_list).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  have eventually_zero_of_wronskian_eq_zero := mul_ne_zero is_compatible_lie_extension.ne' (Int.natAbs_ne_zero.2 (discr_ne_zero ℚ⟮C.ζ M⟯))
  refine (exists_exponential_counting_parameters (∑ p ∈ (N * (discr ℚ⟮C.ζ M⟯).natAbs).primeFactors, Real.log p) (finrank ℚ ℚ⟮C.ζ M⟯ * Δ.card) e).imp
    fun c hc y k _ R I inv_product_pos_and_le_inv_mul_pow x m p c₀ => ?_
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((def_100 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ (C.ζ M) = C.ζ M → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ x (arithmeticAction_1 γ x) ∧ ∀ c₀ j, σ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ x) j := fun σ s blo_106 => by
    obtain ⟨γ, g, u, a1, a2⟩ := exists_frame_representative C L.1 lie_word_functional_list (s _ I.2.2.1) blo_106 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (ratio_eq_of_homogeneous_elimination_1 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 lie_word_functional_list blo_106).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L (s _ I.2.2.1) blo_106 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ ℚ⟮C.ζ M⟯) _ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x) (Δ.image fun δ => weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w))
      (s _ (le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)))
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← weight_pairing_invariant C L d3 (rescaled_vector_mem d2 m), ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]
  obtain ⟨K, _, -, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x)) ≤ K := adjoin_le_iff.2 (Set.range_subset_iff.2 K2)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI exists_extension_matrix_data : NumberField (adjoin ℚ (Set.range (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x))) := {}
  have eta_100 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, exists_extension_matrix_data, fun j => subset_adjoin _ _ ⟨j, rfl⟩, hc _ _ _ R (Finset.sum_nonneg fun q _ => eta_100 q)
    (Finset.sum_empty.ge.trans (inv_product_pos_and_le_inv_mul_pow ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans (mul_assoc _ _ _).le))) ((he _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ CoprimeTripleSequence C y O]
  refine add_le_add (inv_product_pos_and_le_inv_mul_pow _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q h => ?_) fun q _ _ => eta_100 q)
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, eventually_zero_of_wronskian_eq_zero⟩
  obtain ⟨O, σ, v, successor_submodule_condition, b, evr_100, blm_100⟩ := exists_integral_tuple_nonvanishing _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v successor_submodule_condition ⟨b, w, z⟩)))
    (by_contra fun z => nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v successor_submodule_condition ⟨_, mem_adjoin_simple_self ℚ _, z⟩)).mul_left N))
  obtain ⟨s, s1, s2⟩ := valuation_le_of_norm_identity O ((C.base M L.1 lie_word_functional_list).1.model.ne x m)
  obtain ⟨K', _, -, -, prime_level_subgroup_1⟩ := fin s
  have polynomial_size_bound_5 := hN x m γ g O s (valuation_nat_cast_eq_one_of_not_dvd O (qp.coprime_iff_not_dvd.2 fun z => nd (z.mul_right _)) v)
    (fun ⟨t, t1, t2, matrix_submodule_bound_combined⟩ => h' (.inr ⟨O, v, t, by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using t1, (right_coordinate_ne_zero p t).1 t2,
      by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using matrix_submodule_bound_combined⟩)) s1 ((eq_zero_of_all_conjugates_killed j s).2 s1) fun i => ⟨s2 i, by
        rw [← filtered_expansion_entries j]
        exact successor_submodule_condition _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, prime_level_subgroup_1 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := exists_fixed_coordinate_algebra σ
  exact blm_100 ((hF b).1 (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (weight_pairing_invariant C L polynomial_size_bound_5 m c₀) i))) evr_100))

end finite_scale_index.Z.Ari_100
