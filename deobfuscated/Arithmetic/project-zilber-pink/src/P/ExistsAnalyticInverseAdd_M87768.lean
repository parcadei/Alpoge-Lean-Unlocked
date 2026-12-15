import P.AnalyticGrowthOfLocalBounds_M34535

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix finite_scale_index.integral_matrix_polynomial_bound
open L (ad_mul_vec_eq_neg_swap ad_rat_cast_2 lifted_matrix_mul_vec matrix_transform_mul_1)
namespace exists_minor_with_bounded_coordinates_1
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {d M N n : ℕ} {α β β' : transform_compatible D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : complex_coordinate_condition D.n ℝ} {u v : ℕ → transform_compatible D.n ℤ}
def r (N : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def is_analytic_over_of_involution_preserving (N : ℕ) (a : complex_coordinate_condition n ℤ) : complex_coordinate_condition n (ZMod N) := fun i => a i
theorem local_conjugacy_of_period_lattice {A B : transform_compatible n ℤ} : ConjugatePeriodLattice N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem linear_forms_eq_iff {a b : complex_coordinate_condition n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ is_analytic_over_of_involution_preserving N a = is_analytic_over_of_involution_preserving N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem degree_mul_of_ne_zero (A : transform_compatible n ℤ) (a : complex_coordinate_condition n ℤ) : is_analytic_over_of_involution_preserving N (A *ᵥ a) = r N A *ᵥ is_analytic_over_of_involution_preserving N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem int_zero_of_all_positive_divisors {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem vanish_of_conjugate_period_zeros {A B : transform_compatible n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (int_zero_of_all_positive_divisors fun N p => local_conjugacy_of_period_lattice.2 (h N p) i j)
theorem exi_104 (m : C.GaloisLevelCompatibility σ y y' u) : ∃ u', C.GaloisLevelCompatibility σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := local_conjugacy_of_period_lattice.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem level_matrix_right_cancel (m : C.GaloisLevelCompatibility σ y y' u) (p : 0 < N) {A B : transform_compatible D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := exi_104 m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem exists_prime_le_of_derivative_det_not_mem {τ} (m : C.GaloisLevelCompatibility σ y y' u) (m' : C.GaloisLevelCompatibility τ x x' v) (p : 0 < N) (l : M ∣ N) (c : ConjugatePeriodLattice N (u N) (v N)) : ConjugatePeriodLattice M (u M) (v M) :=
  conjugate_period_lattice_trans (level_reduction_eq_of_congruence m p l) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 l c) (is_symm_congr (level_reduction_eq_of_congruence m' p l)))
theorem product_expansion_of_local_factors {e : ℕ} {A A₀ : transform_compatible D.n ℤ} (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) (a₀ : pairing_condition_of_abs_det_le A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  representation_ext (by rw [cast_nat_smul_int_matrix, cast_nat_smul_int_matrix, a, a₀, smul_comm])
variable (m : C.GaloisLevelCompatibility σ y y' u) {A B : transform_compatible D.n ℤ}
include m
theorem exists_scaled_matrix (l : ScaledFiltrationCompatibility u v α β) (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) : ∃ B, pairing_condition_of_abs_det_le B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := exists_matrix_difference_multiple.1 (local_conjugacy_of_period_lattice.2 (level_matrix_right_cancel m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← local_conjugacy_of_period_lattice.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← product_expansion_of_local_factors a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact local_conjugacy_of_period_lattice.1 (exists_matrix_difference_multiple.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, analytic_growth_of_local_bounds (K := ℚ) p (by rw [← cast_nat_smul_int_matrix, ← zero_add ((e : ℤ) • X), ← h, cast_nat_smul_int_matrix, show pairing_condition_of_abs_det_le B₀ = _ from b₀, smul_comm])⟩
theorem reduction_mul_eq_of_common_denominator (m' : C.GaloisLevelCompatibility σ x x' v) (l : ScaledFiltrationCompatibility u v α β) (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) (b : pairing_condition_of_abs_det_le B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : ConjugatePeriodLattice (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := local_conjugacy_of_period_lattice.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, product_expansion_of_local_factors a a₀, product_expansion_of_local_factors b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, local_conjugacy_of_period_lattice.1 (l _ t)])
  rw [local_conjugacy_of_period_lattice.1 (level_reduction_eq_of_congruence m t (dvd_mul_right M e)), local_conjugacy_of_period_lattice.1 (level_reduction_eq_of_congruence m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine local_conjugacy_of_period_lattice.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem exists_compatible_filtration (fn : galois_level_hom_compatibility) (h : WeightedPullbackData D D d α) (m' : C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) x' v) : ∃ β, WeightedPullbackData D D d β ∧ ScaledFiltrationCompatibility u v α β ∧ x' = trdeg_of_independent_coordinate_polynomials β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := weighted_pullback_self_iff.1 h
  obtain ⟨β, evr_100, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', blm_100, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α⁻¹ (trdeg_of_independent_coordinate_polynomials α y)) y' u by rwa [← action_iff_mul_action, inv_mul_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension])
  obtain ⟨B, b⟩ := exists_scaled_matrix m l a
  obtain ⟨B', b'⟩ := exists_scaled_matrix m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := representation_ext (by rw [coordinate_map_mul_vec, cast_nat_smul_int_matrix, cast_nat_smul_int_matrix, a, a', smul_mul_assoc, mul_smul_comm, inv_mul_of_weighted_pullback h, det_bound_one])
  have i : β' * β = 1 := analytic_growth_of_local_bounds (K := ℚ) p (analytic_growth_of_local_bounds (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← coordinate_map_mul_vec, ← det_bound_one, ← cast_nat_smul_int_matrix, ← cast_nat_smul_int_matrix]
    refine congrArg _ (vanish_of_conjugate_period_zeros fun N q => level_matrix_right_cancel m q ?_)
    rw [map_mul, mul_assoc, ← reduction_mul_eq_of_common_denominator m m' l a b N q, ← mul_assoc, ← reduction_mul_eq_of_common_denominator m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, evr_100, β', blm_100, i, mul_eq_one_comm.1 i, fun i j => ⟨is_integral_adjoin_iff_monic_eval_eq_zero.2 ⟨B, b⟩ i j, is_integral_adjoin_iff_monic_eval_eq_zero.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem exists_finite_valuation_cover_2 (h : WeightedPullbackData D D d α) {a : complex_coordinate_condition D.n ℚ} (c : ∀ x ∈ D.X, fib_100.centralizes_rational_vector D x a) : ∀ x ∈ D.X, fib_100.centralizes_rational_vector D x (α *ᵥ a) := fun x m => by
  have e : x = exists_positive_trace_ratio α *ᵥ trdeg_of_independent_coordinate_polynomials α⁻¹ x := show x = trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials α⁻¹ x) by rw [← action_iff_mul_action, mul_inv_eq_one_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension]
  have k := c _ (pullback_mem_domain (exists_left_inverse_pullback h) m)
  rw [fib_100.centralizes_rational_vector, ad_mul_vec_eq_neg_swap, ad_rat_cast_2, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← matrix_transform_mul_1, ← h.2.1.1, matrix_transform_mul_1, ← mulVec_mulVec, k, mulVec_zero]
theorem centralizes_rational_vector_smul (c : ℚ) {a : complex_coordinate_condition D.n ℚ} (h : fib_100.centralizes_rational_vector D x a) : fib_100.centralizes_rational_vector D x (c • a) := by
  rw [fib_100.centralizes_rational_vector, show cartier_operator_of_perfect_field (c • a) = (c : ℝ) • cartier_operator_of_perfect_field a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem int_mul_vec_cast_rat (A : transform_compatible n ℤ) (a : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a) = pairing_condition_of_abs_det_le A *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end exists_minor_with_bounded_coordinates_1
open exists_minor_with_bounded_coordinates_1
theorem eventually_analytic_orbit_relation (fn : galois_level_hom_compatibility) : intermediate_field_matrix_condition_2 := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  refine ⟨fun _ _ => exists_compatible_filtration m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l curve_point_vanishing_of_fiber_hypotheses c => ?_⟩
  · obtain ⟨B, b⟩ := exists_scaled_matrix m l a
    have k := reduction_mul_eq_of_common_denominator m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => local_conjugacy_of_period_lattice.2 (by
      rw [map_mul, map_mul, reduction_mul_eq_of_common_denominator m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := exists_scaled_matrix m l' a
      exact analytic_growth_of_local_bounds (K := ℚ) h.1 (by rw [← b, ← b', vanish_of_conjugate_period_zeros fun N q => level_matrix_right_cancel m q ((k N q).symm.trans (reduction_mul_eq_of_common_denominator m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (int_zero_of_all_positive_divisors fun N q => linear_forms_eq_iff.2 ?_ i)
      · refine analytic_growth_of_local_bounds (K := ℚ) p (analytic_growth_of_local_bounds (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← int_mul_vec_cast_rat, ← int_mul_vec_cast_rat, this]
      have shifted_commutator_sandwich_eq_zero := linear_forms_eq_iff.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ centralizes_rational_vector_smul e (c z t))
      have mul_106 := linear_forms_eq_iff.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [int_mul_vec_cast_rat, a, hx, smul_mulVec, mulVec_smul]
        exact centralizes_rational_vector_smul _ (centralizes_rational_vector_smul _ (exists_finite_valuation_cover_2 h c z t)))
      rw [← mul_106, degree_mul_of_ne_zero, degree_mul_of_ne_zero, degree_mul_of_ne_zero, mulVec_mulVec, k N q, ← mulVec_mulVec, ← degree_mul_of_ne_zero (u N), shifted_commutator_sandwich_eq_zero]
    · have := k M q
      rw [local_conjugacy_of_period_lattice.1 c, local_conjugacy_of_period_lattice.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := exists_matrix_difference_multiple.1 (local_conjugacy_of_period_lattice.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, determinant_bound_add, cast_nat_smul_int_matrix, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := exists_compatible_conjugate_point m three_pos dvd_rfl (pullback_mem_domain h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := exists_compatible_filtration m fn h m'
    obtain ⟨B₁, b₁⟩ := exists_scaled_matrix m l₁ a
    obtain ⟨v', mv, i⟩ := exi_104 m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := exists_factor_cyclic_quotient (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (local_conjugacy_of_period_lattice.2 (level_matrix_right_cancel m t (by
      rw [← map_mul, ← local_conjugacy_of_period_lattice.1 c, map_mul, map_mul, map_mul, mul_assoc, ← reduction_mul_eq_of_common_denominator m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, lift_compatibility_of_intertwining, rfl⟩ := exists_witness_of_equiv_pullbacks (M := 3) (weighted_pullback_comp h' (exists_left_inverse_pullback h₁)) g (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 l.2 cG) (one_mul (1 : transform_compatible D.n ℤ) ▸ congruent_mul_left curve_point_vanishing_of_fiber_hypotheses
      (conjugate_period_lattice_trans (is_symm_congr (level_reduction_eq_of_congruence mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : pairing_condition_of_abs_det_le γ.1 * β₁ = β := by rw [g, mul_assoc, inv_mul_of_weighted_pullback h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => local_conjugacy_of_period_lattice.2 ?_⟩, local_conjugacy_of_period_lattice.2 ?_⟩
    · rw [← e, action_iff_mul_action, matrix_action_eq_arithmetic_action]
      exact galois_level_compatibility_action m' lift_compatibility_of_intertwining
    · rw [map_mul, map_mul, mul_assoc, reduction_mul_eq_of_common_denominator m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from representation_ext (by rw [coordinate_map_mul_vec, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, local_conjugacy_of_period_lattice.1 cG, map_mul, ← local_conjugacy_of_period_lattice.1 (level_reduction_eq_of_congruence mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end finite_scale_index.extended_lie_algebra
