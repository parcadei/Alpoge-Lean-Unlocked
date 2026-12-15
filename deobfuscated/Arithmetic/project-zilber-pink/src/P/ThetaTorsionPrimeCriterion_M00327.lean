import P.CoordinateMapZero_M44171

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.A
open Matrix Complex PadicInt
open multivariate_polynomial_analytic_hypothesis (Pad_200)

theorem theta_torsion_prime_criterion (analytic_estimate_of_symplectic_shift : valuation_integrality_condition_4) (tor : H.rational_box_arithmetic_condition) (abs_charpoly_coeff_le : has_prescribed_valuation_exponents.integral_polynomial_condition_9) (good : has_prescribed_valuation_exponents.analytic_number_field_condition_1) (absolute_valuation_bound_1 : exists_padic_intertwiner_of_odd_prime) (exists_adjoin_range_factorization : multivariate_polynomial_valuation_condition_1) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (S : DerivationEmbeddingInvariance)
    (cyc : G.theta_field_condition_3 S) (h_arg_2319 : RankedValueSpace.theta_relation_condition S) (con : period_tuple_condition S) : even_theta_valuation_condition_1 S := fun D complexity_select_option y k combine_arithmetic_bounds r tendsto_inv_pow_at_top_zero => by
  obtain ⟨g, c, ζ, z, h_arg_2319⟩ := h_arg_2319 D complexity_select_option
  obtain ⟨c', ζ', z', con⟩ := con D complexity_select_option
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D complexity_select_option g.𝔱 _ ⟨g.exi_138.1, fun b => (g.exi_138.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero])⟩
  have le : D.subobject_of_weighted_submodule D.y₀ ≤ g.𝔱 := sInf_le g.exi_138.1.2
  have cm : D.complex_matrix_function_condition D.y₀ := ⟨g.exi_138.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.exi_138.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, complex_function_space, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, h_loc_24946, h_arg_14755⟩ : ∃ K : Top.BoundedLieFiltration, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@h_loc_24946 _) (@h_loc_24946 _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, is_compatible_lie_extension, g_of_lefschetz_and_symmetric_operators⟩ := (good D (S.C D)).1 k y combine_arithmetic_bounds
  haveI := combine_arithmetic_bounds.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := abs_charpoly_coeff_le (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have exi_138 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have prime_ideal_matrix_lift : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have exists_square_decomposition_of_quartic : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have exi_119 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_arg_2319 p v (by omega) one.1 (fx _ (prime_ideal_matrix_lift _ (.inl rfl)))
  obtain ⟨u, unflatten_column, submodule_rank_bound⟩ := exists_adjoin_range_factorization.1 p e.toLoc
  have exists_uniform_valuation_bound_of_is_algebraic : TupleClosureAxioms u e.w := fun x => by rw [unflatten_column]; exact e.valuation_le_pow_of_mem_pow x
  have weierstrass_invariants_and_torsion_mem : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    mem_adjoin_iff_exists_preimage analytic_estimate_of_symplectic_shift u (by omega) (by rw [unflatten_column]; exact one.2 a ha)
  have map_affine_points : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := weierstrass_invariants_and_torsion_mem a ha; exact (u.hj b).1
  obtain ⟨matrix_transform_bound, matrix_transform_bound_mono_1⟩ := absolute_valuation_bound_1 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (eventually_analytic_orbit_relation D (S.C D) p matrix_transform_bound matrix_transform_bound_mono_1).1 u y ⟨combine_arithmetic_bounds.1, map_affine_points _ (l1 combine_arithmetic_bounds.2.2.1), fun i j => map_affine_points _ (l1 (combine_arithmetic_bounds.2.2.2 i j))⟩
  obtain ⟨measure_parameter, t₀, -⟩ := (eventually_analytic_orbit_relation D (S.C D) p matrix_transform_bound matrix_transform_bound_mono_1).1 u _ ⟨h₀.1, map_affine_points _ (exists_square_decomposition_of_quartic h₀.2.2.1), fun i j => map_affine_points _ (exists_square_decomposition_of_quartic (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : transform_compatible D.n ℤ_[p]), padic_unit_stabilizer_condition σ z → CompatibleLevelCorrespondences (S.C D) σ D.y₀ D.y₀ a → (matrix_condition_quadratic_update a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.exi_101 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (unflatten_column ▸ one.mono (h_arg_14755.trans exi_119)) σ h z a c m⟩
  have e₀ : measure_parameter = (-ε) • I • block_mem_lie_algebra_iff D.y₀ := by
    obtain ⟨-, ρ, mk, exists_finite_level_representatives, a⟩ := t₀
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := proj_comp_smul_add h₀.1
    have f := fun σ h => cyc σ h _ _ (bounded_eliminant_integrality σ) (mk σ h)
    have m1 := fun i j => weierstrass_invariants_and_torsion_mem _ (exi_119 (hK i j).1)
    have dot_product_singleton_words := fun i j => weierstrass_invariants_and_torsion_mem _ (exi_119 (hK i j).2)
    have tez_100 := wt matrix_transform_bound_mono_1 u exists_finite_level_representatives _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have twm_100 := wt matrix_transform_bound_mono_1 u exists_finite_level_representatives _ (-ε) dot_product_singleton_words fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, mul_one]; module
    have analytic_tensor_entry := wt matrix_transform_bound_mono_1 u exists_finite_level_representatives (1 - D.exi_101 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (dot_product_singleton_words i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, mul_one, one_mul, zpow_zero]; module
    apply L.ad_injective_1 (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring]
    rw [sub_mul, sub_mul, one_mul, tez_100, twm_100] at analytic_tensor_entry
    show _ = _ • I • D.complex_structure_intertwine D.y₀
    rw [← closed_pair_orbit_bound]; push_cast at analytic_tensor_entry ⊢
    linear_combination (norm := module) analytic_tensor_entry
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w matrix_transform_bound Q _ y measure_parameter θ (by omega) (by rw [unflatten_column]; exact one.1) (weierstrass_invariants_and_torsion_mem _ (prime_ideal_matrix_lift _ (.inr rfl))) exists_uniform_valuation_bound_of_is_algebraic matrix_transform_bound_mono_1 q ⟨i, ch⟩
      (is_algebraic_of_forall_valuation_subrings exists_uniform_valuation_bound_of_is_algebraic (by rw [unflatten_column]; exact g_of_lefschetz_and_symmetric_operators p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, exists_finite_level_representatives, a⟩ := t
    obtain ⟨x, x1, deformed_anticommutator⟩ := RankedValueSpace.exists_automorphism_determining_element k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact matrix_transform_bound_mono_1.loc u {x} ρ Q ⟨hypersurface_bound_of_jacobian u x1, exists_finite_level_representatives.2.1, fun σ h τ h' => exists_finite_level_representatives.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, evr_100, blm_100⟩ := exists_finite_level_representatives.2.2.2 η h; ⟨b, evr_100, fun σ h => blm_100 σ (s h)⟩⟩
      fun σ h => v σ _ (deformed_anticommutator σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end finite_scale_index.IntegralExtensions.A
