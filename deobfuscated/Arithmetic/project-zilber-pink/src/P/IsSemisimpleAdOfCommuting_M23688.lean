import P.IsIntegralOfPrimeLocalTests_M83276

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.IntegralLinearAlgebra
open Matrix Polynomial finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open polynomial_differentiation_condition_1 (com_124)
open finitary_prime_condition (Val SeparatingLevelCoordinates)
variable {n : ℕ}

theorem bounded_generated_family_transfer {M B : transform_compatible n ℚ} {P : ℂ[X]} (h : aeval (com_124 M) P = com_124 B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show com_124 (M ^ k) = com_124 M ^ k from map_pow rational_matrix_complexification M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem weighted_monomial_mem {A : transform_compatible n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (com_124 A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := factorial_mem_prime_of_log_norm_bound ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (index_le_of_coeff_not_dvd A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply rational_matrix_complexification A _).trans (by rw [minpoly.aeval, map_zero])
theorem exists_primitive_residue_multiple {A B : transform_compatible n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, logarithmic_error_bound_1⟩ := weighted_monomial_mem a
  obtain ⟨T, eq_zero_of_forall_lie_eq_zero, eT⟩ := weighted_monomial_mem b
  obtain ⟨s1, s2⟩ := polynomial_growth_and_local_extension logarithmic_error_bound_1
  obtain ⟨t1, t2⟩ := polynomial_growth_and_local_extension eT
  obtain ⟨_, shifted_commutator_sandwich_eq_zero, mul_106⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS eq_zero_of_forall_lie_eq_zero) (Nat.mul_le_mul cS eq_zero_of_forall_lie_eq_zero)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 shifted_commutator_sandwich_eq_zero
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (mul_106 (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), bounded_generated_family_transfer (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, BoundedThetaHom S (com_124 A) q.1 * BoundedThetaHom T (com_124 B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => BoundedThetaHom S (com_124 A) z * BoundedThetaHom T (com_124 B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : com_124 B * (BoundedThetaHom S (com_124 A) q.1 * BoundedThetaHom T (com_124 B) q.2) = q.2 • (BoundedThetaHom S (com_124 A) q.1 * BoundedThetaHom T (com_124 B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (com_124 B) (c.symm.map rational_matrix_complexification), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show com_124 (A + (k : ℚ) • B) = com_124 A + com_124 ((k : ℚ) • B) from map_add rational_matrix_complexification _ _, complexify_nat_smul, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ}
theorem den (o : D.SmallRangeSequence 𝔱 x) {δ : transform_compatible D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : polynomial_ideal_point_set_condition N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.subalgebra_compatibility 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : exists_positive_trace_ratio δ *ᵥ x = x := sub_eq_zero.1 (local_approximation_bound.map_mem_of_generators_mem ((exists_positive_trace_ratio δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := symplectic_similitude_product_transport o.1 h.1 u (by rw [hom_intertwines_ad h, f]) N
  obtain ⟨g, G, e⟩ := exists_bounded_annihilating_polynomial_2 (eA ▸ (Matrix.isIntegral A).map int_matrix_to_rat_1) s b
  obtain ⟨k, K, r, e'⟩ := G.coordinate_derivative_of_simple_root N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.scaled_ball_mean_le_integral p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := fun a => by
    rw [local_approximation_bound.int_mul_vec_cast_rat, ← eA]
    exact congrArg (· *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (aeval_algHom_apply int_matrix_to_rat_1 A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * scaled_mul_mem_filtration D.L ℚ = scaled_mul_mem_filtration D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * scaled_mul_mem_filtration D.L ℚ), ← i, ← mul_assoc, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, finite_type_of_open_fiber_point, exists_spanning_families_of_power_bound a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem is_semisimple_ad_of_commuting (o : D.SmallRangeSequence 𝔱 x) (ce : D.exists_common_valuation_denominator 𝔱 = 𝔱) {b : complex_coordinate_condition D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (cartier_operator_of_perfect_field b)) (ad D.L ℝ x) := by
    have := ad_mul_vec_eq_commutator (L := D.L) x (cartier_operator_of_perfect_field b)
    rw [mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (ce.ge m)) x o.2.2, ad_zero_2] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine minpoly_separable_of_normal (R' := -ad D.L ℝ (cartier_operator_of_perfect_field b)) (local_approximation_bound.matrix_pos_def_of_mem o.1) ?_ ?_ <;> rw [← ad_rat_cast_2]
  · rw [IsHypersurfacePresentation.exists_exponential_summability, mul_neg, neg_mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem uniform_points_of_uniform_bounds (pow_100 : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) : root_coroot_compatibility_3 := fun D => by
  obtain ⟨c, PP, c0, R⟩ := pow_100 D
  choose C hC using fun P => fib_100.InvariantSubmodule.exists_quadratic_lattice_bound (D := D) separating_coordinates_smul P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize int_109 : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h exi_145 fx => ?_⟩
  obtain ⟨d₁, b₁, exists_continuous_polynomial_divided_difference⟩ := den o h exi_145 fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have weighted_projectors_mul_inverse := ((canonical_heights D 3).1 γ).1 hγ |>.1
  have galois_valuation_estimate := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights group_module_condition_2 weighted_projectors_mul_inverse (lie_compatible_of_small_range o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r galois_valuation_estimate (local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse exists_continuous_polynomial_divided_difference)
  have norm_bound_operator_action : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => mem_matrix_centralizer_iff.1 (ce.ge q) a p
  have gi : ∀ y, inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ inv_height_bound_iff_mul_mem γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (lift_mul_inv_and_inv_mul γ).2).trans (one_mulVec y)
  have tm : ∀ w, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [local_approximation_bound.int_mul_vec_cast_rat, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : complex_coordinate_condition D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s off_diagonal_entry_eq_zero ih =>
      obtain ⟨w, exists_approximation_of_norm_lt, localize_at_element⟩ := ih
      obtain ⟨k, bilinear_operation_bound, ack_lower_bounds⟩ := exists_primitive_residue_multiple (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, norm_bound_operator_action _ (tm w) _ (tm (Pi.single j 1)), ad_zero_2])) (is_semisimple_ad_of_commuting o ce (tm w))
        (is_semisimple_ad_of_commuting o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem off_diagonal_entry_eq_zero, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (exists_approximation_of_norm_lt i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast bilinear_operation_bound) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          ad_add_3, ad_smul_of_comm_ring]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨ack_lower_bounds, fun i p => Algebra.adjoin_singleton_le ?_ (localize_at_element i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ ack_lower_bounds (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, exists_approximation_of_norm_lt, localize_at_element⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga localize_at_element
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)} := fun b p => gi b ▸ fib_100.InvariantSubmodule.pow_le_restrict_scalars pj galois_valuation_estimate
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)}).toSubmodule.comap (matrix_to_derivation_polynomial D.L ℚ ∘ₗ (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin))
    (fun j => by have := localize_at_element j (Finset.mem_univ j); rwa [local_approximation_bound.int_mul_vec_cast_rat] at this) ⟨b, p, rfl⟩
  have zc : int_matrix_to_rat_1 (ad D.L ℤ a) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := exists_bounded_annihilating_polynomial_2 (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map int_matrix_to_rat_1) (is_semisimple_ad_of_commuting o ce ta) fun z u ne e => by
    rw [show com_124 (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = ad D.L ℂ fun i => a i by ext i j; simp [com_124, ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply]] at e
    have e' : exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ _ = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ _ := congrArg (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, mul_ad_eq_ad_mul weighted_projectors_mul_inverse, ← mulVec_mulVec, mulVec_smul, show exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (norm_eigenvalue_le_1 (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using exists_approximation_of_norm_lt k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.coordinate_derivative_of_simple_root 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.scaled_ball_mean_le_integral (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have le_one_sub_inv_mul := Nat.pow_pos (n := 2) exists_continuous_polynomial_divided_difference.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← int_109]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨norm_bound_operator_action _ ta b, fun z => ce.le (mem_matrix_centralizer_iff.2 fun y p => ?_)⟩, al b⟩, ⟨F.local_congruence_of_intertwining, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) q = ad D.L ℚ y := e
    have a1 := ev ((norm_bound_operator_action _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (ad_mul_vec_self_1 y))
    · rw [a2, h0, zero_smul]
    · rw [ad_zero_2, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply int_matrix_to_rat_1 _ _).symm.trans (Eq.trans ?_ (map_zero int_matrix_to_rat_1).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.definable_coordinate_bounds z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end finite_scale_index.integral_polynomial_hypothesis.IntegralLinearAlgebra
