import P.ExistsIterateStablePrimeSubset_M64119

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation finite_scale_index.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
theorem mem_root_coroot_span_top (x : complex_coordinate_condition n F) : x ∈ root_coroot_span F (⊤ : RootCorootAxioms n) := mem_rat_span_iff_forall_linear.2 fun _ => trivial
theorem finrank_root_coroot_span_le (U : RootCorootAxioms n) : Module.finrank F (root_coroot_span F U) ≤ Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  refine (Submodule.finrank_mono (t := Submodule.span F (Set.range fun i => le_iterate_succ_of_le_cube F (b i).1)) (Submodule.span_le.2 ?_)).trans
    ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  rintro _ ⟨x, m, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => b.repr ⟨x, m⟩ i, funext fun j => ?_⟩
  have := congrArg (fun z : U => ((z.1 j : ℚ) : F)) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem root_coroot_span_sup_range {U : RootCorootAxioms n} {α : transform_compatible n ℚ} (h : ∀ x, ∃ a ∈ U, ∃ z, x = a + α *ᵥ z) (x : complex_coordinate_condition n F) :
    x ∈ root_coroot_span F U ⊔ LinearMap.range (α.map Rat.cast : transform_compatible n F).mulVecLin :=
  one_mulVec x ▸ maps_root_coroot_span_into 1 (fun x _ => by
    obtain ⟨a, m, z, rfl⟩ := h x
    exact Submodule.mem_sup.2 ⟨_, mem_root_coroot_span m, _, ⟨le_iterate_succ_of_le_cube F z, cast_mul_vec_1 α z⟩, funext fun i => by simp [le_iterate_succ_of_le_cube]⟩) x (mem_root_coroot_span_top x)
theorem ad_vanishes_on_span {Lt : IntegralLieBracket n} {U : RootCorootAxioms n} (h : ∀ a ∈ U, ∀ b ∈ U, ad Lt ℚ a *ᵥ b = 0) : ∀ a ∈ root_coroot_span F U, ∀ b ∈ root_coroot_span F U, ad Lt F a *ᵥ b = 0 :=
  fun a m => maps_root_coroot_span_into (W := ⊥) _ fun b m' => show _ = 0 by
    rw [ad_mul_vec_eq_neg_swap, show ad Lt F (le_iterate_succ_of_le_cube F b) *ᵥ a = 0 from maps_root_coroot_span_into (W := ⊥) _ (fun x k => show _ = 0 by
      rw [ad_rat_cast_1, cast_mul_vec_1, h b m' x k, iterate_map_zero_1]) a m, neg_zero]
theorem rational_transform_condition.exists_alg_equiv_of_fixed_values {Lt : IntegralLieBracket n} {g a a' : transform_compatible n F} (h : rational_transform_condition Lt g) (m : SurjectiveParabolicLieEndomorphism Lt a) (e : a * a' = 1) : rational_transform_condition Lt (a * g * a') := by
  rw [rational_transform_condition, Matrix.map_mul, Matrix.map_mul]
  exact (PolynomialMatrices_3.unipotent_inverse_and_conjugation h).2.2 _ _ (map_ad_intertwining m _) (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)])
theorem exists_nonzero_ad_basis_action {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) {t : transform_compatible n F} (h : t ∈ growth_subalgebra.T H ⊤) {i} (hi : H.wt i ≠ 0) (e : t i i = 1) :
    ∃ j, t j j = 1 ∧ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ≠ 0 := by
  obtain ⟨j, o⟩ := growth_subalgebra.binary_lie_comparison_property.adj_100 σ i
  obtain ⟨m, ν, c⟩ := σ.homogeneous_triple_comparison hi o
  obtain ⟨a, k⟩ := growth_subalgebra.binary_lie_comparison_property.mid c
  obtain ⟨u, -, rfl⟩ := growth_subalgebra.binary_lie_comparison_property.mem_coordinate_space_iff.1 h
  refine ⟨j, ?_, fun z => k (by simpa [growth_subalgebra.coeff_derivative_recurrence] using congrFun z a)⟩
  have := congrArg Units.val (growth_subalgebra.binary_lie_comparison_property.evaluation_add u (H.wt i) (H.wt j))
  simp only [growth_subalgebra.binary_lie_comparison_property.exists_uniform_fixed_space_bounds, diagonal_apply_eq] at e ⊢
  rw [o, growth_subalgebra.binary_lie_comparison_property.unit_product_zero, Units.val_mul, e, one_mul] at this
  exact this.symm
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
theorem EtaleSolution.exists_simple_lie_retract {P : WittCoordinateLift e} {c x h} (a : EtaleSolution P c x h) (u : Lie.ProductFieldAutomorphism e.H.L h) (z z') :
    P.E *ᵥ ad D.L ℂ z *ᵥ z' = ad e.H.L ℂ (P.E *ᵥ z) *ᵥ P.E *ᵥ z' := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, -, -, spe_100⟩, -, E₀, on, finite_prime_condition_of_max_valuation_diff⟩ := a
  have f := (c.fr _ _ _ on).2.1.2.1
  rw [← e.hH.2.1] at f
  simp only [← spe_100, finite_prime_condition_of_max_valuation_diff, ← mulVec_mulVec]
  rw [← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion u.2, show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α *ᵥ ad D.L ℂ z *ᵥ z' = _ from SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (map_ad_intertwining k.2.1.1 (Rat.castHom ℂ)) z z', mulVec_mulVec _ E₀, f,
    ← mulVec_mulVec]
  rfl

omit [Fact p.Prime] in
theorem exists_nonzero_specialization_factor (split_frame_polynomial_bound : differential_integrality_property) (germ_bound_of_invertible_intertwiner : intermediate_field_property_1) (exists_uniform_power_kernel_bound : fixed_space_and_image_decomposition) (commutant_of_repeated_blocks : prime_matrix_level_condition) : valuative_field_condition_2 := fun D C g complexity_select_option => by
  obtain ⟨c2, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g complexity_select_option
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 h_le_2666 derivation_coordinate_eq_sum ⟨d, cd, α, hk, e1, e2, spe_100⟩ weierstrass_invariants_and_torsion_mem => ?_⟩
  obtain ⟨h_mem_1524, core_of_explicit_bounds⟩ := split_frame_polynomial_bound p e eg (by omega)
  have projection_eq_of_bracket_eq_zero : 3 < p := by omega
  have projective_filtration_family := a1.2.1.2
  have map_zeta_ratio_inv_action := K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero projective_filtration_family
  have determinant_product_equations_of_fintype := K.inv_mul_of_mem_fiber projection_eq_of_bracket_eq_zero projective_filtration_family
  have pre_100 : ∀ g ∈ e.eventual_transform_set, ∀ q, rational_transform_condition D.L (eval_polynomial_substitution q (exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype g)) := fun g m q => by
    rw [show exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (h_mem_1524 g m q).exists_alg_equiv_of_fixed_values (product_field_automorphism_of_transform (core_of_explicit_bounds _ projective_filtration_family).1 q).2 (by rw [← map_mul, map_zeta_ratio_inv_action, map_one])
  have f1 : skew_adjoint_of_hermitian_contraction p α⁻¹ * Z.a = Z.a * η := (congrArg (skew_adjoint_of_hermitian_contraction p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.pullback_factor_inv_mul hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← transform_single_one, ← K.mul_inv_eq_one_of_weighted_pullback hk, matrix_lift_mul_2, ← Matrix.mul_assoc]
    exact congrArg (fun E : OrthogonalTripotentDecomposition e => E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α⁻¹) spe_100
  have map_ring_bifiltration_exp_mul_exp : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α⁻¹ Z.y = Z.y := (congrArg (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α⁻¹) e1).trans (by rw [← action_iff_mul_action, K.inv_mul_of_weighted_pullback hk, trace_one_ne_zero_of_finite_extension]; rfl)
  have hδ := K.exists_left_inverse_pullback hk
  generalize α⁻¹ = δ at f1 f2 map_ring_bifiltration_exp_mul_exp hδ
  have lie_bracket_matrix_intertwine : skew_adjoint_of_hermitian_contraction p δ = exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype η := adjoint_eq_subspace_image map_zeta_ratio_inv_action f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, exists_common_period_mod_ideal⟩ := exists_uniform_power_kernel_bound D _ hy d δ ℚ_[q.1.1] hδ map_ring_bifiltration_exp_mul_exp (lie_bracket_matrix_intertwine ▸ pre_100 η h_le_2666 q : rational_transform_condition D.L (eval_polynomial_substitution q (skew_adjoint_of_hermitian_contraction p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → eval_polynomial_substitution q (η ^ m) *ᵥ eval_polynomial_substitution q Z.a⁻¹ *ᵥ le_iterate_succ_of_le_cube _ a = eval_polynomial_substitution q Z.a⁻¹ *ᵥ le_iterate_succ_of_le_cube _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * skew_adjoint_of_hermitian_contraction p (δ ^ m) by
        rw [padic_map_pow, lie_bracket_matrix_intertwine, ← map_pow, show exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, determinant_product_equations_of_fintype, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show eval_polynomial_substitution q (skew_adjoint_of_hermitian_contraction p (δ ^ m)) *ᵥ le_iterate_succ_of_le_cube _ a = _ from cast_mul_vec_1 _ a, k]
    have u := product_field_automorphism_of_transform (core_of_explicit_bounds _ (K.fiber_mul_inv_and_mem projection_eq_of_bracket_eq_zero projective_filtration_family).2).1 q
    have := weierstrass_invariants_and_torsion_mem m m0 _ _ (t a k) (t b k')
    rw [← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion u.2, ← mulVec_zero (eval_polynomial_substitution q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, ad_rat_cast_1, cast_mul_vec_1, ← iterate_map_zero_1] at this
    exact coordinate_extension_injective this
  have bracket_eq_zero_of_fixed := exists_common_period_mod_ideal 1 one_pos
  rw [pow_one] at bracket_eq_zero_of_fixed
  have i0 : root_datum_compatible D 𝔱 δ := ⟨hδ.2.1, (ideal_point_of_weighted_pullback hδ).2.1, fun a m => (bracket_eq_zero_of_fixed.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (bracket_eq_zero_of_fixed.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (root_coroot_span ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : transform_compatible D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => root_coroot_span_sup_range bracket_eq_zero_of_fixed.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (eval_polynomial_substitution q (skew_adjoint_of_hermitian_contraction p (δ - 1))).rank ≤ (eval_polynomial_substitution q (η - 1)).rank := by
      rw [skew_adjoint_sub, endpoint_order_one, lie_bracket_matrix_intertwine, map_sub_one_rev, show exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (finrank_root_coroot_span_le 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact polynomial_pow_fix_iff_mul_vec_zero.2 fun q' => (germ_bound_of_invertible_intertwiner D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((exists_common_period_mod_ideal m m0).1 a).1) _ _ (pre_100 g m q')
      (Commute.map (lie_bracket_matrix_intertwine ▸ Commute.map k (exists_alg_equiv_of_fixed_values map_zeta_ratio_inv_action determinant_product_equations_of_fintype) : Commute _ (skew_adjoint_of_hermitian_contraction p δ)) (eval_polynomial_substitution q')) a m'
  · have σ := e.hH.1
    obtain ⟨h_lt_242, h_arg_1351, h_arg_6512⟩ := inv_mem_and_mul_inv σ t1.1
    have mul_le_small_rpow : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := growth_subalgebra.exists_diagonal_of_mem t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, transform_single_one, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            h_arg_1351, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, matrix_lift_mul_2,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ root_coroot_span ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.surjective_aeval_of_presentation_equiv a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (root_coroot_span_sup_range (exists_common_period_mod_ideal m m0).2 y)
        have h3 : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ ^ m) *ᵥ a - a = 0 := by
          have := maps_root_coroot_span_into (W := ⊥) (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, cast_mul_vec_1, ((exists_common_period_mod_ideal m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have abv_100 := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : transform_compatible D.n ℂ) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (δ ^ m) - integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, transform_single_one,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, h_arg_6512, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at abv_100
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [abv_100.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', exists_integral_commutator_expansion⟩ := exists_nonzero_ad_basis_action σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, dot_product_singleton_words, h4⟩ := h2 i' k'
      refine exists_integral_commutator_expansion ?_
      rw [← h3, ← h4, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion ((exists_of_even_theta_bounds σ ℂ).product_automorphism_of_fixed_vectors h_lt_242).2, ← a1.exists_simple_lie_retract a2, ad_vanishes_on_span (fun a m b m' => (mt.2 b).1 m' a m) a m1 b dot_product_singleton_words,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => mul_le_small_rpow i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, commutant_of_repeated_blocks _ _ _ σ ℂ _ t2.2 mul_le_small_rpow _ (mul_mem (mul_mem h_lt_242
      (map_mem_growth_subalgebra two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((exists_alg_equiv_of_fixed_values h_arg_6512 h_arg_1351).comp e.K.subtype.mapMatrix))⟩⟩

end finite_scale_index.RankedValueSpace
