import P.LiftResidueArray_M03519
import P.PolynomialExpressionBoundMapOfMonomial_M12834
import P.WeightedIrreducibilityBounds_M90463
import P.ExistsBoundedEliminantOfInvariantFamil_M17148

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d : ℕ} {α β : transform_compatible D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : complex_coordinate_condition D.n ℝ} {u : ℕ → transform_compatible D.n ℤ}

theorem exi_102 (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) : growth_group_specialization_invariance := fun _ _ H s => (bounded_analytic_chart_of_prime weighted_projectors_mul_inverse s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ growth_subalgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ growth_subalgebra.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ growth_subalgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ growth_subalgebra.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (map_aeval_matrix (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          growth_subalgebra.map_matrix_mem_top (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem algebraic_independent_of_adjoin_eq_top (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) : analytic_differentiability_condition_3 := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) (e ▸ σ.scaled_mul_mem_filtration) f1 f2
  exact (B.exists_intertwiner_of_ad_equivariant s1 f2 (B.mem_fixed_span_iff.1 (B.mem_grid_of_level_three h3 wei_130 homogeneous_triple_comparison (projection_mem_subgroup h q)))).imp fun _ v => ⟨B.factor_pos_and_le norm_lt_one_of_trace_bounds σ (e ▸ v.1), v.2⟩
theorem residue_lift_of_matrix_identity (h : ∀ A, (∀ y ∈ D.X, fib_100.centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A)) → α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) : lift_residue_array D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [fib_100.centralizes_rational_vector, e', show cartier_operator_of_perfect_field ((b.1 : ℚ) • a) = (b.1 : ℝ) • cartier_operator_of_perfect_field a from funext fun i => by simp [cartier_operator_of_perfect_field], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem exists_uniform_etale_bound {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul 3) (h : y ∈ D.X) : C.GaloisLevelCompatibility (.refl ℂ) y (arithmeticAction_1 γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem components_eq_zero_of_eventually_vanish : polynomial_elimination_condition_13 := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => residue_lift_of_matrix_identity fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (exists_uniform_etale_bound g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : transform_compatible D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = intermediate_field_of_polynomial_hypotheses α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (map_mul_vec_comp_eq_comp_mul_vec _ α x).symm
    have z : ∀ y ∈ D.X, fib_100.centralizes_rational_vector D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * intermediate_field_of_polynomial_hypotheses α = E * intermediate_field_of_polynomial_hypotheses β from q, sub_self]) y c) i
      simpa [IsHypersurfacePresentation.complex_structure_intertwine, ad, mulVec, dotProduct, Matrix.sum_apply, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, w] using this)
    have k : ∀ {d α}, WeightedPullbackData D D d α → lift_residue_array D α → (α *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ w = x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.2.1.1 (mul_inv_eq_one_of_weighted_pullback h)]
    have o : w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := cartier_operator_of_perfect_field w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, scaled_mul_mem_filtration, cartier_operator_of_perfect_field] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem polynomial_relation_condition_holds_3 : differential_generators_action_pullback := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, arithmeticAction_1 γ y ∈ D.X := fun γ g y X => matrix_action_eq_arithmetic_action γ y ▸ (exists_intertwining_congruence_element g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (exists_uniform_etale_bound (inv_mem g) (x γ g y X)) ((inverse_action_action γ y).symm ▸ m)) M j c
  have e : ∀ U, pairing_condition_of_abs_det_le γ₁.1 * (α * pairing_condition_of_abs_det_le γ.1) - pairing_condition_of_abs_det_le U = (pairing_condition_of_abs_det_le γ₁.1 * α - pairing_condition_of_abs_det_le (U * γ⁻¹.1)) * pairing_condition_of_abs_det_le γ.1 := fun U => by
    rw [sub_mul, ← coordinate_map_mul_vec, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((action_iff_mul_action α _ y).trans (congrArg _ (matrix_action_eq_arithmetic_action γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (coordinate_map_mul_vec _ _).symm)))
  · rw [show integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ₁.1 * (α * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) - integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u _) = _ from e _, matrix_lift_mul_2, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [pairing_condition_of_abs_det_le]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.map_ad_intertwining (Rat.castHom ℂ) (exists_intertwining_congruence_element g).2.1.1 (block_mem_lie_algebra_iff (arithmeticAction_1 γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← inverse_action_action γ⁻¹ y, inv_inv, IsHypersurfacePresentation.complex_structure_intertwine]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [block_mem_lie_algebra_iff, arithmeticAction_1, inv_height_bound_iff_mul_mem, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem exists_two_point_matrix (m : C.GaloisLevelCompatibility σ y y' u) : ∃ a : transform_compatible D.n (EventuallyRingHom p), TwoPointTestFunction u a :=
  uniform_bound_of_projective_generators prod_vars_is_homogeneous (fun M => skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (u M))) fun M M' c _ d => hermitian_contraction_identity ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem residue_lift_of_two_point (m : C.GaloisLevelCompatibility σ y y' u) (l : TwoPointTestFunction u (skew_adjoint_of_hermitian_contraction p β)) : lift_residue_array D β := residue_lift_of_matrix_identity fun A t => funext fun i =>
  have k : TwoPointTestFunction (fun _ => of fun i _ => A i) (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (of fun i _ => A i))) := fun _ _ _ => conjugate_period_lattice_refl
  congrFun₂ (modulus_inj ((local_matrix_map_mul _ _).trans (two_point_test_unique h3 (two_point_test_function_mul l k)
    (tendsto_of_entrywise_difference k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem exists_integral_prime_power_multiple (c : d.Coprime p) (l : TwoPointTestFunction u (skew_adjoint_of_hermitian_contraction p β)) (h : ∃ A, pairing_condition_of_abs_det_le A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, pairing_condition_of_abs_det_le A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := eqv_of_affine_relation one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem mem_of_iterate_smul_relation (fn : galois_level_hom_compatibility) : theta_locus_cardinality_criterion := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : TwoPointTestFunction u (skew_adjoint_of_hermitian_contraction p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.symplectic_phase_eq.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_of_integer_matrix (u (3 * M))) (lift_congruent_one (inv_mem (((s.tower_1 M 0 k).1 c c (germ_expression_refl (admissible_of_germ_bound_zero (germ_expression_bound_transport a)))).2 γ g a).1) hp)
    have t' := valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ⁻¹) (matrix_congruent_of_equiv hp b)
    rw [← local_matrix_map_mul, ← mul_assoc, ← show inv_height_bound_iff_mul_mem _ = _ * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le _ from matrix_cast_mul_1 _ γ, inv_mul_cancel, factor_mul_inv, one_mul] at t'
    rw [one_mul] at t
    exact conjugate_period_lattice_trans (hermitian_contraction_identity ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (conjugate_lattice_of_inclusion (Dvd.intro_left 3 rfl) (is_symm_congr (conjugate_period_lattice_trans t' t)))
  refine ⟨residue_lift_of_two_point h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := weighted_pullback_self_iff.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := exists_two_point_matrix (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α⁻¹ (trdeg_of_independent_coordinate_polynomials α c)) c u by
    rwa [← action_iff_mul_action, inv_mul_of_weighted_pullback hk, trace_one_ne_zero_of_finite_extension])
  have q := exists_residue_intertwining h3 t l l'
  have i : β' * α' = 1 := modulus_inj (mul_right_cancel_of_mem_fiber h3 (skew_adjoint_mem_fiber hd) (by
    rw [local_matrix_map_mul, mul_assoc, q, ← mul_assoc, exists_residue_intertwining h3 t' l' l, mul_assoc, pullback_factor_inv_mul hk, endpoint_order_one, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := weighted_pullback_self_iff.2 ⟨d0, mul_eq_one_comm.1 i, g, g', scaled_compatibility_congruence t mk h4, scaled_compatibility_congruence t' m' h5⟩
  obtain rfl : skew_adjoint_of_hermitian_contraction p (α' * δ * α⁻¹) = a := by rw [local_matrix_map_mul, local_matrix_map_mul, q, mul_assoc, matrix_transform_mul_inverse hk, mul_one]
  have hb := weighted_pullback_comp (weighted_pullback_comp hk' hd) (exists_left_inverse_pullback hk)
  obtain ⟨-, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := weighted_pullback_self_iff.1 hb
  obtain ⟨w, monodromy_sup, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := exists_two_point_matrix (p := p) monodromy_sup
  obtain rfl : b = _ := (inv_eq_left_inv (two_point_test_unique h3 (two_point_test_function_mul lb l') fun M M0 _ => by
    rw [← endpoint_order_one, ← det_bound_one]; exact hermitian_contraction_identity (hw M M0))).symm.trans (inv_skew_adjoint_eq hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, inv_mul_of_weighted_pullback hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨weighted_pullback_self_iff.2 ⟨hp.pos, evr_100, blm_100, def_100, exists_integral_prime_power_multiple k l' par_102, exists_integral_prime_power_multiple k lb auxiliary_height_bound⟩, det_bound_one ▸ eqv_of_affine_relation three_pos
    (conjugate_period_lattice_trans (is_symm_congr (l' 3 three_pos (curve_point_vanishing_of_fiber_hypotheses h3))) (hermitian_contraction_identity (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, residue_lift_of_two_point h3 m' l'⟩

end finite_scale_index.observable_filtration_of_binary_height_bound
