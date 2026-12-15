import P.ReductionBounds_M55320
import P.ContDiffClmApplyOfContDiff_M66556
import P.TendstoOfFlatValuationTransfer_M91826
import P.LieWeightGenerator_M65558
import P.LieWordBoundOfInjectiveSumElim_M63997

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PolynomialExtension
open MvPolynomial weierstrass_series_ideal
open SiegelGeometry.F
theorem factorial_matrix_family_bound (e : ℕ) : PolynomialMethods.number_field_polynomial_bound.finite_matrix_coordinates e (e.factorial + 3 * e + 4) := by
  refine fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using function_family_on_set.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have evr_100 : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := independent_restrictions_le_height_bound (value_direct_sum_ge_log_card (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (function_family_on_set.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine place_order_antitone (homogeneous_relation_bound_2 G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.algebraic_relation_of_cofinite_specializations 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)
end finite_scale_index.indexed_polynomial_row.PolynomialExtension
namespace finite_scale_index.indexed_polynomial_row.EventuallyRingHom
open MvPolynomial hiding funext
open Finset Filter Topology
theorem linear_matrix_family_bound (e : ℕ) : True ∧ PolynomialMethods.number_field_polynomial_bound.finite_matrix_index e (2 * e + 3) := ⟨trivial, fun κ x P h1 h2 h3 => by_contra fun p0 => by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 (mt (factorial_smul_alternating_expansion fun (μ : P.support) (ν : Fin e → Fin (κ + 1)) =>
    ∏ i, ((ν i : ℕ) : ℂ) ^ μ.1 i).1 fun ⟨c, c0, z⟩ => c0 (funext fun μ => by
      have := exists_finite_analytic_test (P := ∑ μ : P.support, monomial μ.1 (c μ)) (totalDegree_finsetSum_le fun μ _ =>
        (totalDegree_monomial_le _ _).trans ((le_totalDegree μ.2).trans h2)) fun ν => by
          simpa [eval_monomial, Finsupp.prod_fintype] using congrFun z ν
      simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using congrArg (·.coeff μ.1) this))
  have z := (factorial_smul_alternating_expansion fun (μ : P.support) ν => ∏ i, x ν i ^ μ.1 i).2 ⟨fun μ => P.coeff μ, fun w =>
    (support_nonempty.2 p0).elim fun μ a => mem_support_iff.1 a (congrFun w ⟨μ, a⟩), funext fun ν =>
      (Finset.sum_apply _ _ _).trans ((sum_coe_sort P.support fun μ => P.coeff μ * ∏ i, x ν i ^ μ i).trans
        ((eval_eq' _ _).symm.trans (h3 ν)))⟩ f
  have l : 1 ≤ ‖(Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det‖ := by
    have c : (Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det =
        ((Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℤ) ^ μ.1 i).det : ℤ) :=
      Eq.trans (congrArg _ (Matrix.ext fun _ _ => by simp)) ((Int.castRingHom ℂ).map_det _).symm
    rw [c] at hf ⊢
    rw [Complex.norm_intCast]
    exact Int.cast_one.symm.trans_le ((Int.cast_le.2 (Int.one_le_abs (Int.cast_ne_zero.1 hf))).trans_eq Int.cast_abs)
  have h_loc_22067 : Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have b : ∀ ν i, rational_matrix_point_condition (κ + 1) (Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3))) 1 (x ν i) (ν i : ℕ) := fun ν i => by
    have : ‖((ν i : ℕ) : ℂ)‖ ≤ κ := (Complex.norm_natCast _).trans_le (Nat.cast_le.2 (ν i).is_le)
    rw [rational_matrix_point_condition, pow_one, Nat.cast_one, one_mul]
    exact ⟨(norm_le_insert' _ _).trans (add_le_add this ((h1 ν i).trans h_loc_22067)), this.trans (le_add_of_nonneg_right zero_le_one),
      (h1 ν i).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left κ.cast_nonneg))⟩
  rw [← norm_neg, ← zero_sub, ← z, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib] at l
  replace l := l.trans ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s _ => le_of_eq_of_le (by
    rw [← mul_sub, norm_mul]
    rcases Int.units_eq_one_or s.sign with w | w <;> simp [w])
    (rational_matrix_point_condition.witt_filtration_finset_prod univ fun μ : P.support => rational_matrix_point_condition.witt_filtration_finset_prod univ fun i => (b (f (s μ)) i).pow (μ.1 i)).2.2))
  have N := (support_card_and_exponents_le h2).trans (Nat.pow_le_pow_left (κ + 1).le_succ _)
  have n := sum_le_card_nsmul univ _ κ fun (μ : P.support) _ => finite_conjugates_of_integral_tuple h2 μ.2
  rw [card_univ, Fintype.card_coe, smul_eq_mul] at n
  rw [card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at l
  rw [Fintype.card_fin] at N
  generalize P.support.card = M, ∑ μ : P.support, ∑ i, μ.1 i = k at l n N
  have := two_pow_succ_le_of_scale_separation ((κ + 2) ^ (2 * e + 3))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_ofNat] at this
  replace l : 2 ^ (κ + 2) ^ (2 * e + 3) ≤ M.factorial * (k * (κ + 1) ^ k) := by exact_mod_cast this.trans l
  replace l := l.trans (Nat.mul_le_mul (M.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le M))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right one_lt_two, pow_add, pow_mul', sq] at l
  have p : 1 ≤ (κ + 1).succ ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change _ ≤ (κ + 2) ^ e at p N
  generalize (κ + 2) ^ e = A at *
  have a1 := Nat.mul_le_mul N N
  have a2 := Nat.mul_le_mul_left (κ + 2) (n.trans (Nat.mul_le_mul_right κ (N.trans (Nat.le_mul_self A))))
  have a3 := Nat.mul_le_mul p p
  generalize A * A = A' at *
  nlinarith [Nat.zero_le (A' * κ), Nat.zero_le (A' * κ ^ 2), Nat.zero_le (A' * κ ^ 3)]⟩
theorem shifted_matrix_family_bound (e : ℕ) : True ∧ PolynomialMethods.number_field_polynomial_bound.polynomial_identity_at_dimension e (e + 4) := ⟨trivial, fun A l φ u a κ B P h1 h2 p0 h3 _ h4 h5 => by
  obtain ⟨ν, hν⟩ := not_forall.1 (mt (exists_finite_analytic_test h3) p0)
  obtain ⟨G, ev, co⟩ := exists_polynomial_with_support_control P fun i => ν (some i)
  have period_function_space : G ≠ 0 := fun w => hν (by
    rw [show (fun o => ((ν o : ℕ) : ℂ)) = fun o => o.elim ((ν none : ℕ) : ℂ) ((1 : ℂ) • fun i => ((ν (some i) : ℕ) : ℂ)) from
      funext fun o => by cases o <;> simp, ← ev, w, Polynomial.eval₂_zero])
  have total_degree_aeval_le_sq : Tendsto (fun s : ℂ => s • fun i => ((ν (some i) : ℕ) : ℂ)) (𝓝 0) (l.map u) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ _)).mono_right h2
  obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero⟩ := exists_nonzero_coeff_vanishing period_function_space (a := a) fun p c => by
    filter_upwards [total_degree_aeval_le_sq (image_mem_map ((h1.eventually c).and h5))] with s w
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := w
    exact ⟨φ y, mixed_anticommutator_eq_scaled_delta.1, by rw [ev, ← show u y = s • _ from y2]; exact mixed_anticommutator_eq_scaled_delta.2⟩
  refine ⟨_, Polynomial.leadingCoeff_ne_zero.2 com_109, fun b c => (transform_submodule_eq
    (B := P.support.card * (Real.exp B * ((κ + 1) ^ κ : ℕ))) com_109 shifted_commutator_sandwich_eq_zero (fun j => ?_) b c).imp_right fun w s => (w s).trans ?_⟩
  · obtain ⟨T, t, w⟩ := co k j
    rw [w]
    refine ⟨IsIntegral.sum _ fun μ _ => (h4 μ).1.mul (isIntegral_natCast _), fun s => ?_⟩
    rw [map_sum]
    refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (Real.exp B * ((κ + 1) ^ κ : ℕ)) fun μ m => ?_)).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card t)) (by positivity)))
    rw [_root_.map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    refine mul_le_mul ((h4 μ).2 s) (Nat.cast_le.2 ?_) (Nat.cast_nonneg _) (Real.exp_pos B).le
    have := finite_conjugates_of_integral_tuple h3 (t m)
    rw [Fintype.sum_option] at this
    refine le_trans ?_ (Nat.pow_le_pow_right κ.succ_pos ((Nat.le_add_left _ _).trans this))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (ν (some i)).2.le _
  have N := support_card_and_exponents_le h3
  rw [Fintype.card_option, Fintype.card_fin] at N
  have := (Nat.cast_le.2 (degree_product_le_double_power N)).trans (two_pow_succ_le_of_scale_separation ((κ + 2) ^ (e + 4)))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [Real.exp_add, mul_left_comm _ (Real.exp B), mul_left_comm _ (Real.exp B)]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos B).le⟩
end finite_scale_index.indexed_polynomial_row.EventuallyRingHom
namespace finite_scale_index.indexed_polynomial_row.EventuallyRingHom
open NumberField Height Finset
open Module (finrank)
open scoped IntermediateField
theorem indexed_polynomial_row_bound_1 (r : ℕ) : True ∧ PolynomialMethods.number_field_polynomial_bound.subextension_at_dimension r (r + 2) := ⟨trivial, fun k x B f constantZero_1 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact pointed_extension_bound (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have padic_field_derivation : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg padic_field_derivation constantZero_1]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_embedding_le_house_4 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))⟩
end finite_scale_index.indexed_polynomial_row.EventuallyRingHom
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open MvPolynomial hiding funext
open Matrix Complex finite_scale_index.Z.Ari_100 finite_scale_index.analytic_matrix_data.K
open finite_scale_index.fib_100 (generated_le_of_subset inverse_action_action local_conjugacy_of_period_lattice)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply one_matrix_action)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_matrix_data (height_estimate_of_quartic_duplication)
open finite_scale_index.W (TaggedMatrixPreservation)
open finite_scale_index.H (aeval_preserves_congruence)
open SiegelGeometry.F (exists_valuation_comparison_family)
theorem binary_polynomial_continuity_bound (cn : smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (exists_common_pullback_ring : prime_field_condition_10) (ad : dedekind_domain_condition_22) (dg : height_bound_condition_3) (ind : analytic_differentiability_condition_3) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (n s : ℕ) :
    PolynomialMethods.number_field_polynomial_bound.indexed_row_scaling_specialization n s (n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2))) := by
  refine fun D w r z Δ N M m x δ nn E M0 exists_monic_division_degree_bound h inj => ?_
  classical
  obtain ⟨c, -⟩ := ch D
  have lie_word_functional_list := (dvd_mul_right 3 _).trans exists_monic_division_degree_bound
  obtain ⟨-, -, -, wei_121, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  have I := fun i j => ordered_family_iso_of_lift ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, finite_type_countable_fibre_relations _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ matrix_degree_condition_1 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D.norm_kronecker_eq_mul 3, δ i j * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := affine_relation_arithmetic_action (I i j) ⟨_, a1 i j⟩ (a2 i j) exists_monic_division_degree_bound (exists_entry_sub_one_eq_mul g)
    obtain ⟨β, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (I i j) (congruence_subgroup_decomposition g)) (ordered_family_iso_inv (I i j))) s1 s2
    exact ⟨β, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (I i j))]⟩
  have am := fun i => small_range_of_fixed_family (I i) (h i).1 fun j => ((h i).2 j).2.2
  have homogeneous_relation_matrix := fun i => fixed_point_theta_estimate (I i) (l i) al ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 M0 lie_word_functional_list b (h i).1 fun j => ((h i).2 j).2.2
  have mollify_support_and_fderiv := fun i => (al D M _ θ 𝒯 M0 lie_word_functional_list b _ _ (L.lie_compatible_of_small_range (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 lie_word_functional_list b ⊤ D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  rw [show mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact rescaled_vector_mem g n.1)
    fun y n => mem_orbit_closure_of_mem ⟨n, L.mem_derivation_residue_set_top⟩] at t1 t2
  have de : D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = W.differential_anticommutes_with_action D := by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, inf_eq_right.2 fun _ _ => L.mem_derivation_residue_set_top]; rfl
  have pow_mem_span_of_homogeneous : ∀ i e, ideal_tuple_condition (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) (⋃₀ {W | SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W = e ∧ Maximal (fun W => SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W ∧ W ⊆ integral_matrix_candidates (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.dyadic_quadratic_valuation_bound ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := exists_equations_for_integral_candidates (I i) (l i) cn c E lie_word_functional_list
    rw [← v, ← t2]
    refine exists_common_pullback_ring _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) wei_121 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.exists_nilpotent_stabilizer y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) (E.exists_valuation_comparison_family a), a0⟩
  choose d C _ d1 d2 _ using fun i => exists_uniform_height_constants dg ind count_le_succ_height_mul_pi E ⟨M0, lie_word_functional_list, le_rfl, generated_le_of_subset lie_word_functional_list⟩ (L.lie_compatible_of_small_range (am i)) fun k =>
    local_bound_mono (pow_mem_span_of_homogeneous i _ k) subset_rfl (fun y n => ⟨_, ⟨mollify_support_and_fderiv i, homogeneous_relation_matrix i⟩, mem_orbit_closure_of_mem n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have projection_eq_of_bracket_eq_zero : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i)) (x i),
    Nat.lt_succ_of_le (sandwiched_adjoint_mem.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (projection_eq_of_bracket_eq_zero _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have homogeneous_frobenius_lift : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → integral_matrix_candidates (δ i') ⊆ integral_matrix_candidates (δ i) :=
    fun i i' e => integral_matrix_candidates_mono fun j => by
      obtain ⟨S, s1, s2⟩ := substitution_sub_one_radius.1 (fib_100.conjugate_period_lattice_of_dvd_1 exists_monic_division_degree_bound (local_conjugacy_of_period_lattice.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := eq_of_nsmul_eq_of_pos ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (M := 3) (ordered_family_iso_mul_1 (I i j) (ordered_family_iso_inv (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (I i' j))]⟩
  have k : ∀ i, _ → D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i)) (x i) = D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i₀)) (x i₀) ∧ integral_matrix_candidates (δ i) = integral_matrix_candidates (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (homogeneous_frobenius_lift _ _ u.1.symm).antisymm (homogeneous_frobenius_lift _ _ u.1)⟩
  refine (rel_index_bound_and_finite_cover (w := w) (C := C) ad G _ (fun i u => ?_) (pow_mem_span_of_homogeneous i₀ (D.dyadic_quadratic_valuation_bound (fixes_complex_span (δ i₀)) (x i₀)))
    (W := fun i => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(homogeneous_relation_matrix i).1.1, Set.subset_sUnion_of_mem ⟨(mollify_support_and_fderiv i).trans e1, e2 ▸ homogeneous_relation_matrix i⟩, fun j v le => inj (le.antisymm ((homogeneous_relation_matrix i).2
      ⟨(homogeneous_relation_matrix j).1.1, (homogeneous_relation_matrix j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (mem_orbit_closure_of_mem n)⟩
  · have h_loc_11377 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left h_loc_11377 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (sandwiched_adjoint_mem.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (sandwiched_adjoint_mem.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (projection_eq_of_bracket_eq_zero _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (sandwiched_adjoint_mem.trans nn) 2)))
theorem number_field_comparison_of_continuity (cn : smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (exists_common_pullback_ring : prime_field_condition_10) (ad : dedekind_domain_condition_22) (dg : height_bound_condition_3) (ind : analytic_differentiability_condition_3) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) : PolynomialMethods.number_field_polynomial_bound.continuous_measure_condition := fun e =>
  ⟨PolynomialExtension.factorial_matrix_family_bound e, (EventuallyRingHom.linear_matrix_family_bound e).2, (EventuallyRingHom.shifted_matrix_family_bound e).2, (EventuallyRingHom.indexed_polynomial_row_bound_1 e).2, binary_polynomial_continuity_bound cn ch exists_common_pullback_ring ad dg ind bounded_aeval_int al count_le_succ_height_mul_pi ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 e⟩
end finite_scale_index.indexed_polynomial_row.differential_independence_3
