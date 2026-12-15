import P.ExistsUniformTraceBound_M49227

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation finite_scale_index.L
variable {D : IsHypersurfacePresentation} {p : ℕ} {U : RootCorootAxioms D.n}
theorem mem_root_span_of_local_mem {v : complex_coordinate_condition D.n (EventuallyRingHom p)} (h : ∀ q : prime_matrix_type p, (fun i => v i q) ∈ root_coroot_span ℚ_[q.1.1] U) : v ∈ root_span_mod p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : skew_adjoint_of_hermitian_contraction p π *ᵥ v = v := funext fun i => funext fun q => by
    have := maps_root_coroot_span_into (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, cast_mul_vec_1, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((eval_matrix_mul_vec q (skew_adjoint_of_hermitian_contraction p π) v).trans this) i
  rw [← e, show skew_adjoint_of_hermitian_contraction p π *ᵥ v = ∑ j, v j • isa_101 p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem ad_mem_root_coroot_span {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : complex_coordinate_condition D.n F} (m : x ∈ root_coroot_span F U) : ∀ y ∈ root_coroot_span F U, ad D.L F x *ᵥ y ∈ root_coroot_span F U :=
  maps_root_coroot_span_into _ fun y u => ad_mul_vec_eq_neg_swap (L := D.L) x _ ▸ neg_mem (maps_root_coroot_span_into _ (fun z v => by rw [ad_rat_cast_1, cast_mul_vec_1]; exact mem_root_coroot_span (h y u z v)) x m)
theorem pow_mul_vec_mem_of_invariant {n : ℕ} {F : Type} [Field F] {A : transform_compatible n F} {W : Submodule F (complex_coordinate_condition n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := mul_vec_mem_of_mem_adjoin_1 h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem tendsto_coeff_sum_smul (grp : even_theta_relations_condition_5) (split_frame_polynomial_bound : differential_integrality_property) (wr : intermediate_field_property_1) (sum_vanishes_iff_on_uniqueness_sets : exists_period_pairing_of_finite_orbit) (mem_of_scaled_integral : inverse_mul_vec_mem_root_coroot_span) (keep : prime_matrix_condition) (exists_ring_model_of_product_independence : polynomial_family_property_1) (h_arg_4930 : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : iterated_bound_of_le :=
    fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g complexity_select_option
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk root_system_element cg weierstrass_invariants_and_torsion_mem exists_rational_intertwiner_of_weight_vanishing mem_level_three_of_related mt tγ pair_eq_code_of_equality h_loc_13021 h_loc_8447
    ⟨m, θ', m0, h_loc_14783, index_equiv_3⟩ => ?_⟩
  obtain ⟨extend_with_witnesses, G2, -, level_subgroup, -⟩ := grp p e eg (by omega)
  obtain ⟨h_mem_1524, core_of_explicit_bounds⟩ := split_frame_polynomial_bound p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (extend_with_witnesses e.eventual_transform_set (.inl (.inr rfl))).2
  have weighted_projectors_mul_inverse := fun g (m : g ∈ fib_100 D p) => (core_of_explicit_bounds g m).1
  obtain ⟨γ', h_loc_20169, l'⟩ := level_subgroup _ _ _ mk
  obtain rfl : γ = γ' := eq_of_all_level_congruences hp.out h3 fun M l => valuation_condition_iff_cartier_1.2 fun q =>
    (valuation_condition_iff_cartier_1.1 (root_system_element M l.1 l.2.2) q).symm.trans (valuation_condition_iff_cartier_1.1 (l' M l.1 l.2.2) q)
  have matrix_condition_of_principal_part := ad_mul_vec_eq_zero_of_mem gen.1.2.2 fun a h => ad_mul_vec_antisymm (gen.2.2.1 a h)
  have h_loc_11520 : Commute γ (skew_adjoint_of_hermitian_contraction p θ) := commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 (weighted_projectors_mul_inverse _ h_loc_20169.1) (adic_completion_congr hp.out h3 root_system_element (exists_ring_model_of_product_independence D C _ y u mk t matrix_condition_of_principal_part))
  have r := K.mul_inv_of_mem_fiber h3 mem_level_three_of_related.1
  have l := K.inv_mul_of_mem_fiber h3 mem_level_three_of_related.1
  have definable_formula_forall_of_reindex := (K.inv_mem_matrix_set h3 mem_level_three_of_related).1
  let φ := exists_alg_equiv_of_fixed_values r l
  have h_inj_147 : Function.Injective φ := fun z z' h => ((weighted_projectors_mul_inverse a mem_level_three_of_related.1).1.mul_left_cancel ((weighted_projectors_mul_inverse _ definable_formula_forall_of_reindex).1.mul_right_cancel h))
  have ta : ∀ g, root_coroot_compatibility_3 a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, eval_polynomial_substitution q (φ g) *ᵥ le_iterate_succ_of_le_cube _ z = le_iterate_succ_of_le_cube _ z := fun g =>
    ⟨fun h q z m => polynomial_pow_fix_iff_mul_vec_zero.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (polynomial_pow_fix_iff_mul_vec_zero.2 fun q => h q z m)⟩
  have h_loc_14883 : ∀ α g, skew_adjoint_of_hermitian_contraction p α * a = a * g → φ g = skew_adjoint_of_hermitian_contraction p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have h_loc_11220 : ∀ g ∈ fib_100 D p, φ g ∈ fib_100 D p := fun g m => K.mul_mem_fiber_index (K.mul_mem_fiber_index mem_level_three_of_related.1 m) definable_formula_forall_of_reindex
  have φv : ∀ q g v, eval_polynomial_substitution q g *ᵥ eval_polynomial_substitution q a⁻¹ *ᵥ v = eval_polynomial_substitution q a⁻¹ *ᵥ eval_polynomial_substitution q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, eval_polynomial_substitution q a⁻¹ *ᵥ eval_polynomial_substitution q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : prime_matrix_type p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := exists_rational_intertwiner_of_weight_vanishing.exi_114 h_arg_4930 gen.1.1 matrix_condition_of_principal_part m0 (A := eval_polynomial_substitution q₀ γ ^ f) ((h_loc_11520.map (eval_polynomial_substitution q₀)).pow_left f)
  have h_loc_3703 := h_loc_13021.mul (h_loc_14783.pow i)
  have h_loc_24581 : φ (γ ^ f * skew_adjoint_of_hermitian_contraction p θ ^ (m * i)) = skew_adjoint_of_hermitian_contraction p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, h_loc_14883 _ _ h_loc_8447, h_loc_14883 _ _ index_equiv_3, local_matrix_map_mul, padic_map_pow]
  generalize δ * θ' ^ i = ρ at h_loc_3703 h_loc_24581
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (le_iterate_succ_of_le_cube _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ eval_polynomial_substitution q₀ a⁻¹ *ᵥ le_iterate_succ_of_le_cube _ z = 0 ∧
      eval_polynomial_substitution q₀ γ *ᵥ eval_polynomial_substitution q₀ a⁻¹ *ᵥ le_iterate_succ_of_le_cube _ z = eval_polynomial_substitution q₀ a⁻¹ *ᵥ le_iterate_succ_of_le_cube _ z := fun k com_109 z h => (hi k com_109 _ (by
    have := φv q₀ ((γ ^ f * skew_adjoint_of_hermitian_contraction p θ ^ (m * i)) ^ k) (le_iterate_succ_of_le_cube _ z)
    rw [map_pow φ, h_loc_24581, ← padic_map_pow ρ, polynomial_pow_fix_iff_mul_vec_zero.1 ((padic_cast_mul_vec _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => fixed_of_pow_fixed_near_one h2 (mul_pos pair_eq_code_of_equality com_109) (substitution_sub_one_radius root_system_element q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k com_109 z h => (mt.2 z).2 fun w v => by
    have s := fx k com_109 w ((h_loc_3703.pow k).2.2 w v)
    have := equivariant_domain_prime_relation q₀ root_system_element weierstrass_invariants_and_torsion_mem s.1 (fx k com_109 z h).1 s.2 (fx k com_109 z h).2
    rw [← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (product_field_automorphism_of_transform (weighted_projectors_mul_inverse _ definable_formula_forall_of_reindex) q₀).2, ad_rat_cast_1, cast_mul_vec_1, ← mulVec_zero (eval_polynomial_substitution q₀ a⁻¹), ← iterate_map_zero_1] at this
    exact coordinate_extension_injective (mulVec_injective_of_isUnit (product_field_automorphism_of_transform (weighted_projectors_mul_inverse _ definable_formula_forall_of_reindex) q₀).1 this)
  obtain ⟨t₀, m₀, sum_vanishes_iff_on_uniqueness_sets⟩ := sum_vanishes_iff_on_uniqueness_sets D 𝔱 x mt
  have chart_linear_comp_eq_transition := fun g (m : g ∈ fib_100 D p) (h : root_coroot_compatibility_3 a 𝔱 g) q => sum_vanishes_iff_on_uniqueness_sets _ _ (product_field_automorphism_of_transform (weighted_projectors_mul_inverse _ (h_loc_11220 g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ fib_100 D p, ∀ g' ∈ fib_100 D p, root_coroot_compatibility_3 a 𝔱 g → root_coroot_compatibility_3 a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => h_inj_147 (eq_of_agree_on_eigenvectors fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (chart_linear_comp_eq_transition g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (chart_linear_comp_eq_transition g m h q) (Commute.refl _)).symm)
  have exists_common_period_mod_ideal : ∀ g ∈ fib_100 D p, root_coroot_compatibility_3 a 𝔱 g → g *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) := fun g m h => polynomial_pow_fix_iff_mul_vec_zero.2 fun q =>
    exists_rational_intertwiner_of_weight_vanishing.exists_base_coordinates_of_galois_stable_line (product_field_automorphism_of_transform (weighted_projectors_mul_inverse g m) q) m0 (by
      have := congrArg (eval_polynomial_substitution q) (cm g m _ (pow_mem_fiber_index (K.skew_adjoint_mem_fiber exists_rational_intertwiner_of_weight_vanishing.1) _) h ((ta _).2 fun q z v => by
        rw [h_loc_14883 _ _ index_equiv_3]; exact (cast_mul_vec_1 _ z).trans (congrArg _ (h_loc_14783.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have local_condition_of_not_dvd : ∀ q, ∀ z ∈ 𝔱, eval_polynomial_substitution q a⁻¹ *ᵥ le_iterate_succ_of_le_cube _ z ∈ root_coroot_span _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := eval_polynomial_substitution q a) (B := eval_polynomial_substitution q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine mem_of_scaled_integral D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt h_loc_3703 reg _ _ (eval_polynomial_substitution q (γ ^ f * skew_adjoint_of_hermitian_contraction p θ ^ (m * i))) (product_field_automorphism_of_transform (weighted_projectors_mul_inverse a mem_level_three_of_related.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = eval_polynomial_substitution q (skew_adjoint_of_hermitian_contraction p ρ) from rfl, ← map_mul, ← h_loc_24581, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, exists_uniform_stabilizer_power (show eval_polynomial_substitution q (skew_adjoint_of_hermitian_contraction p θ) *ᵥ le_iterate_succ_of_le_cube _ z = le_iterate_succ_of_le_cube _ z from (cast_mul_vec_1 θ z).trans
        (congrArg _ (pow_one θ ▸ ((exists_rational_intertwiner_of_weight_vanishing.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact pow_mul_vec_mem_of_invariant (mul_vec_mem_root_coroot_span (keep D C _ y u U mk gen.1) root_system_element q) f _ (mem_root_coroot_span v)
  refine ⟨⟨mem_level_three_of_related, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ h_loc_3703 reg _ _
    (h_mem_1524 _ ((I _ ((I _ (mem_integral_set_of_level_three mem_level_three_of_related)).2.2 g n)).2.2 _ (mem_integral_set_of_level_three (K.inv_mem_matrix_set h3 mem_level_three_of_related))) q) ?_, fun h => ⟨cm g (G2 n) γ h_loc_20169.1 h tγ,
      commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 (weighted_projectors_mul_inverse g (G2 n)) (exists_common_period_mod_ideal g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => mem_root_span_of_local_mem fun q => eval_matrix_mul_vec q _ _ ▸ local_condition_of_not_dvd q z v, fun g m h => ⟨exists_common_period_mod_ideal g (G2 m) h, fun z v => mem_root_span_of_local_mem fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (eval_polynomial_substitution q)
    rwa [h_loc_24581] at this
  rw [eval_matrix_mul_vec, ← lv q fun i => isa_101 p z i q, φv]
  exact mul_vec_mem_of_mem_adjoin_1 (W := (root_coroot_span _ U).comap (eval_polynomial_substitution q a⁻¹).mulVecLin) (fun x w => show eval_polynomial_substitution q a⁻¹ *ᵥ _ ∈ root_coroot_span _ U by
    rw [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (product_field_automorphism_of_transform (weighted_projectors_mul_inverse _ definable_formula_forall_of_reindex) q).2]; exact ad_mem_root_coroot_span gen.1.2.1 (local_condition_of_not_dvd q t₀ m₀) _ w) (chart_linear_comp_eq_transition g (G2 m) h q) _
      (show eval_polynomial_substitution q a⁻¹ *ᵥ _ ∈ root_coroot_span _ U by rw [lv]; exact mem_root_coroot_span v)

end finite_scale_index.RankedValueSpace.A
