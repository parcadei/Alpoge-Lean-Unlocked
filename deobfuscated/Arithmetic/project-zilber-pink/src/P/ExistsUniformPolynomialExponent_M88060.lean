import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ExistsExponentialCountingParameters_M01991
import P.VanishingOfBaseFieldVanishing_M92859

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.Ari_100
open Matrix finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100 IntermediateField Module NumberField
open PolynomialMethods (A is_dependent_over_set)
open PolynomialMethods.Z (stage_bound_mono_1 scale_add exists_uniform_valuation_bound_of_is_algebraic eventually_cubic_difference_relation le_expanded_bound_of_level_le)

theorem level_coset_representative_exists (D : IsHypersurfacePresentation) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (matrix_transformation_group D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ δ ∈ Δ, δ ∈ D.norm_kronecker_eq_mul 3 ∧ γ * δ⁻¹ ∈ D.norm_kronecker_eq_mul M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.norm_kronecker_eq_mul 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (mem_congruence_image_iff g (r1 _ ⟨γ, g, rfl⟩)).2 (local_conjugacy_of_period_lattice.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem exists_uniform_polynomial_exponent_1 {d d' Y c : ℕ} {l R : ℝ} (local_pair_relation : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) local_pair_relation]

theorem graded_analytic_matrix_bound (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (r2 : prime_dvd_discr_of_nontrivial_action) (ga : number_field_prime_condition_16) (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (fr : PolynomialMethods.Z.level_membership_of_coordinate_closeness) : PolynomialMethods.Z.absolute_value_height_condition_9 := by
  intro D C b M a 𝒜 B BranchedFiberData y k _ R I inv_product_pos_and_le_inv_mul_pow x m p c₀
  classical
  have L := BranchedFiberData.lv.1
  have lie_word_functional_list := prime_power_modulus_comparison L
  have hN := fr D C b M a 𝒜 B BranchedFiberData
  obtain ⟨Δ, h_cont_13, hΔ⟩ := level_coset_representative_exists D L.1
  obtain ⟨E, _, e1, e2, spe_100⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, is_dependent_over_set b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | is_dependent_over_set b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | is_dependent_over_set b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI exists_extension_matrix_data : NumberField (adjoin ℚ {z : ℂ | is_dependent_over_set b z}) := {}
    exact ⟨_, exists_extension_matrix_data, fun z m => subset_adjoin _ _ m, h⟩
  have eventually_zero_of_wronskian_eq_zero := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have singleton_height_bound_iff : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at spe_100; exact_mod_cast spe_100) (stage_bound_mono_1 (by omega) b))).trans
      (((pow_succ _ _).ge.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega) (by omega))).trans_eq (scale_add 1 30 b))
  have sz := BranchedFiberData.sz.1
  have polynomial_differentiation_condition_1 : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (le_expanded_bound_of_level_le 1 _)) (h_cont_13.trans (exists_uniform_valuation_bound_of_is_algebraic (b := A 1 b)
    ((exists_uniform_valuation_bound_of_is_algebraic (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := le_expanded_bound_of_level_le 1 b; omega)))).trans
      ((pow_two _).ge.trans (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right _ 3) (by omega)))).trans (by rw [scale_add, scale_add]; exact stage_bound_mono_1 (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((def_100 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ x (arithmeticAction_1 γ x) ∧ ∀ c₀ j, σ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ x) j := fun σ s z => by
    have blo_106 := z _ (e1 _ BranchedFiberData.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := exists_frame_representative C L.1 lie_word_functional_list (s _ I.2.2.1) blo_106 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (ratio_eq_of_homogeneous_elimination_1 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 lie_word_functional_list blo_106).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) blo_106 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x) (Δ.image fun δ => weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← weight_pairing_invariant C L d3 (rescaled_vector_mem d2 m), ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI exists_extension_matrix_data : NumberField ↥(adjoin ℚ (Set.range (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x)) ⊔ E) := {}
  have eta_100 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, exists_extension_matrix_data, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    exists_uniform_polynomial_exponent_1 (Y := A 31 b) (Finset.sum_empty.ge.trans (inv_product_pos_and_le_inv_mul_pow ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ polynomial_differentiation_condition_1)))))
      ((SiegelGeometry.ArithmeticMatrixTheory.IntegralPlaces.P.log_discr_le_finrank_sq_mul_sum_log_primes _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (exists_uniform_valuation_bound_of_is_algebraic (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [scale_add]; exact stage_bound_mono_1 (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ CoprimeTripleSequence C y O]
  refine add_le_add (inv_product_pos_and_le_inv_mul_pow _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => eta_100 q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero eventually_zero_of_wronskian_eq_zero) (Nat.prod_primeFactors_dvd _)).trans singleton_height_bound_iff))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, eventually_zero_of_wronskian_eq_zero⟩
  obtain ⟨O, σ, v, successor_submodule_condition, b, evr_100, blm_100⟩ := exists_integral_tuple_nonvanishing _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have affine_product_remainder_le : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v successor_submodule_condition ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v successor_submodule_condition ⟨b, w, z⟩))) affine_product_remainder_le
  obtain ⟨s, s1, s2⟩ := valuation_le_of_norm_identity O ((C.base M L.1 lie_word_functional_list).1.model.ne x m)
  obtain ⟨K', _, -, -, prime_level_subgroup_1⟩ := fin s
  have polynomial_size_bound_5 := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, matrix_submodule_bound_combined⟩ => h' (.inr ⟨O, v, t, by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using t1, (right_coordinate_ne_zero p t).1 t2,
      by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using matrix_submodule_bound_combined⟩)) s1 ((eq_zero_of_all_conjugates_killed j s).2 s1) fun i => ⟨s2 i, by
        rw [← filtered_expansion_entries j]
        exact successor_submodule_condition _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, prime_level_subgroup_1 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := exists_fixed_coordinate_algebra σ
  exact blm_100 ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (weight_pairing_invariant C L polynomial_size_bound_5 m c₀) i)))) (fun z w => (hF z).2 (affine_product_remainder_le z w)) evr_100))

end finite_scale_index.Z.Ari_100
