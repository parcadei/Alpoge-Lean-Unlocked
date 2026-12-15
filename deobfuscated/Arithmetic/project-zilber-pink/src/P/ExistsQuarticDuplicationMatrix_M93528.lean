import P.BoundedProjectionData_M58353
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ h_loc_11591 t : transform_compatible n F}
theorem conjugate_mem_integral_transform {O : ValuationSubring F} (γ : PolynomialMatrixConditions H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * h_loc_11591 = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * h_loc_11591 ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := exists_normalizer_action γ h
  have k := mul_mem (mul_mem h.1 (binary_lie_comparison_property.mem_group_of_mem_torus a)) (inv_eq_right_inv e ▸ (inv_mem_and_mul_eq_one δ.toPairedRepresentationBounds h.1).1)
  exact δ.tor (parabolic_lie_automorphism_of_mem δ.toPairedRepresentationBounds k) (inv_mem_and_mul_eq_one δ.toPairedRepresentationBounds k).2.1 ((m.exi_104 e).valuation_of_directional_difference (m.mul (rational_adjoint_span_of_mem a))) fun i => binary_lie_comparison_property.matrix_entry_mem_1 γ.d.two k i i
theorem galois_coboundary_pow_mem_torus (γ : PolynomialMatrixConditions H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := inv_mem_and_mul_eq_one γ.d.toPairedRepresentationBounds h
  obtain ⟨a1, w, m, -⟩ := γ.d.mem_twisted_derivation_of_mem a
  have k := mul_mem h1 (map_mem_of_maps_to_subring ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (parabolic_lie_automorphism_of_mem γ.d.toPairedRepresentationBounds k) (inv_mem_and_mul_eq_one γ.d.toPairedRepresentationBounds k).2.1 (fun i j f => exists_bounded_nonvanishing_multiplier τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (eve_101 H.wt w.injective (fun a => (m.ex γ.d.toPairedRepresentationBounds a1 a).imp fun _ => And.left) j) d
variable (E : IsTerm p ε K F)
theorem automorphism_pow_properties (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.exists_independent_descent.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.exists_independent_descent.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem frobenius_scaling_of_pow_mem_subring {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.2.1] at b
  refine (is_unit_at_iff_valuation_eq_one (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.valuation_of_independent_coordinates.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(automorphism_pow_properties E j).2.2.2, ← a]
theorem twisted_conjugation_group_condition (γ : PolynomialMatrixConditions H E.W.toSubring) {g y b : transform_compatible n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (symmetric_shear_conjugation : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (mixed_anticommutator_eq_scaled_delta : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (h_le_4472 : ϱ⁻¹ * y.map E.ι * ϱ * exists_uniform_fixed_space_bounds H (hom_200 E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), IterateGrowthBounds E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := inv_mem_and_mul_eq_one h_loc_14258 h
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one h_loc_13039 symmetric_shear_conjugation
  have cs : ∀ M : transform_compatible n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (automorphism_pow_properties E c).1 _
  have fx : ∀ M : transform_compatible n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (torus_mul_comm (galois_coboundary_pow_mem_torus (pol_113 E γ) E.s h ⟨g_mono_of_inseparable_residue_comparison le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (map_mem_transform_group ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 (E.s ^ c : F ≃+* F) r2), add_le_mul_add_div, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.valuation_of_independent_coordinates.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((exists_primitive_residue_multiple E).eq_pow_of_pow_eq_one (exists_primitive_residue_multiple E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(automorphism_pow_properties E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (eve_101 (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((exists_primitive_residue_multiple E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (exists_primitive_residue_multiple E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have distinguished_value_2 : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) h_le_4472
    beta_reduce at this
    rw [Matrix.map_mul, fx y (mem_top_of_mem y2), fx b (h_le_4472 ▸ mul_mem (mem_top_of_mem y2) (unit_parameter_mem_torus _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (automorphism_pow_properties E c).2.2.1 _ (exists_uniform_residue_bound bs i j), ← h_le_4472,
      show (exists_uniform_fixed_space_bounds H (hom_200 E m)).map (E.s ^ c : F ≃+* F) = exists_uniform_fixed_space_bounds H (hom_200 E m) by
        rw [exists_uniform_fixed_space_bounds, diagonal_map (map_zero _)]
        simp only [prod_neg_adjoint_coordinates, adjoint_conjugate_bracket_coordinates, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (automorphism_pow_properties E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ add_le_mul_add_div).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (germ_inverse_identities _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact map_mem_of_maps_to_subring (E.σ : K →+* K) h_loc_13039.two (sigma_mem_subring E) ih
  have k : ∀ j : ℕ, ∃ u : transform_compatible n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact lift_compatibility_of_intertwining.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, add_le_mul_add_div]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem mixed_anticommutator_eq_scaled_delta (map_mem_of_maps_to_subring (E.σ : K →+* K) h_loc_13039.two (sigma_mem_subring E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.σ g2), pow_succ']
        rfl
      · convert conjugate_mem_integral_transform (valuation_matrix_structure E γ) a (mul_reverse_mul_eq_one add_le_mul_add_div (map_mul_eq_one_1 E.s r2)) (map_mem_transform_group (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 mem_subfield_of_algebraic_sequence)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.s r2), BoundedProjectionData]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), distinguished_value_2, triple_sub_one_mul_eq_zero]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := k c
  have mul_106 : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact lift_compatibility_of_intertwining.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, add_le_mul_add_div, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds r2],
        by rw [pow_succ', Matrix.map_mul, triple_sub_one_mul_eq_zero, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩ := inv_mem_and_mul_eq_one h_loc_13039 (pl (u ^ (p ^ c - 1)) (pow_mem (height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (by
    have := mul_mem (mul_mem h (binary_lie_comparison_property.mem_group_of_mem_torus (mem_top_of_mem mem_subfield_of_algebraic_sequence))) r1
    rwa [mul_assoc ϱ⁻¹, analytic_growth_of_local_bounds r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (mem_top_of_mem mem_subfield_of_algebraic_sequence)
      obtain ⟨d, d1, d2⟩ := mem_coordinate_space_iff.1 mem_subfield_of_algebraic_sequence
      rw [triple_sub_one_mul_eq_zero, d2] at f
      rw [(mul_106 _).2.1, d2, exists_uniform_fixed_space_bounds, diagonal_pow, IterateGrowthBounds, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine mem_matrix_set_iff.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact frobenius_scaling_of_pow_mem_subring E (inv_sqrt_one_add_sq_mem d1 _) (by simpa [exists_uniform_fixed_space_bounds] using exists_uniform_residue_bound f i i)
      · exact zero_mem _))
  have := mul_mem bracket_quadratic_form_le (mul_106 (p ^ c - 1)).1
  rwa [← analytic_growth_of_local_bounds g2 (g.map _), ← mul_assoc _ g, analytic_growth_of_local_bounds definable_formula_exists_arrays] at this
theorem exists_quartic_duplication_matrix : RankedValueSpace.arithmetic_polynomial_hypothesis_2 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.valuation_of_independent_coordinates.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => eventually_distance_bound_of_rationality E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : PolynomialMatrixConditions H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  have h_loc_18904 := valuation_matrix_structure E γ
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := inv_mem_and_mul_eq_one h_loc_14258 h
  obtain ⟨w, m, hw, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, ⟨s, s1, w', s2, mul_vec_eq_zero_of_det_ne_zero⟩, g, symmetric_shear_conjugation, ν, hν, ⟨k, shifted_commutator_sandwich_eq_zero, r⟩, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := compare_etale_solutions E γ
    (reduction_to_complete_local_rings E γ (u c2 (by omega)) (eventually_distance_bound_of_rationality E (Nat.coprime_of_lt_prime E.valuation_of_independent_coordinates.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (local_transfer_of_factorial_unit E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one h_loc_13039 symmetric_shear_conjugation
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := inv_mem_and_mul_eq_one h_loc_14258 shifted_commutator_sandwich_eq_zero
  have h_loc_8123 := mul_reverse_mul_eq_one (rpow_two_div_eq (H := H) ν E.v) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have r' : ϱ⁻¹ = k⁻¹ * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ mul_reverse_mul_eq_one (map_mul_eq_one_1 E.ι g2) h_loc_8123)
  obtain ⟨t, t1, t2, k₀, matrix_submodule_bound_combined, integral_base_of_positive_level, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := o097893 E h_loc_8123 (w := w) (by
    rwa [r', r, Matrix.map_mul, OrthogonalParitySystem, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining)] at hw) γ hν shifted_commutator_sandwich_eq_zero rfl m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply (fun i f => f.2) (by omega)
  replace matrix_submodule_bound_combined := filtration_antitone inf_le_left matrix_submodule_bound_combined
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := inv_mem_and_mul_eq_one h_loc_13039 (mul_mem matrix_submodule_bound_combined s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := map_mem_of_maps_to_subring (E.σ : K →+* K) h_loc_13039.two (sigma_mem_subring E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), IterateGrowthBounds E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem bracket_quadratic_form_le (plane_curve_parametrization_sum E γ hν (mul_mem (mul_mem g1 a) symmetric_shear_conjugation) (by
      have := b.exists_alg_equiv_of_fixed_values (mem_matrix_set_of_mem_group h_loc_18904 shifted_commutator_sandwich_eq_zero) (mem_matrix_set_of_mem_group h_loc_18904 mul_106)
      rw [mul_one, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, r', r] at this
      simpa only [multilinear_map_list_sum, Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_one] using this))) (mul_mem matrix_submodule_bound_combined s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem symmetric_shear_conjugation (g_mono_of_inseparable_residue_comparison le_top (mul_mem matrix_submodule_bound_combined s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ add_le_mul_add_div).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_loc_8123).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_le_4472, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_loc_8123, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := inv_mem_and_mul_eq_one h_loc_14258 (map_mem_valuation_group E γ s1)
  have inv_seven_mem_valuation_subring : Mat_100 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem bracket_quadratic_form_le mixed_anticommutator_eq_scaled_delta) (sg (mul_mem (filtration_antitone inf_le_left integral_base_of_positive_level) s1)), ?_⟩, mem_matrix_set_iff (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (correction_integrality_iff_growth.1 b), twisted_conjugation_group_condition E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_le_4472 pl rfl, s.map E.ι,
    ⟨g_mono_of_inseparable_residue_comparison le_top (map_mem_valuation_group E γ s1), fun j f => (inv_seven_mem_valuation_subring.ex h_loc_14258 (map_mem_valuation_group E γ s1) j).imp fun i e => inv_seven_mem_valuation_subring.homogeneous_gradient_estimate f e.1⟩, _,
    mul_mem (mul_mem (map_mem_valuation_group E γ bracket_quadratic_form_le) (filtration_antitone inf_le_left map_zeta_ratio_inv_action)) (map_mem_valuation_group E γ s1), correction_integrality_iff_growth.2 ?_, ?_⟩
  · rw [← filtration_map_fixed E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.exists_uniform_valuation_bound_of_is_algebraic mul_vec_eq_zero_of_det_ne_zero, analytic_growth_of_local_bounds (weight_neg_mul_weight _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (mem_matrix_set_of_mem_group h_loc_18904 mul_106) (mem_matrix_set_iff.2 fun i j => ?_)) (mem_matrix_set_of_mem_group h_loc_18904 (map_mem_valuation_group E γ (mul_mem matrix_submodule_bound_combined s1)))
    rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.valuation_of_independent_coordinates.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem bracket_quadratic_form_le mixed_anticommutator_eq_scaled_delta) (sg (mul_mem matrix_submodule_bound_combined s1))
  · have := determinant_product_equations_of_fintype.exists_alg_equiv_of_fixed_values (mem_matrix_set_of_mem_group h_loc_18904 (map_mem_valuation_group E γ bracket_quadratic_form_le)) (mem_matrix_set_of_mem_group h_loc_18904 (map_mem_valuation_group E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, map_mul_eq_one_1 E.ι eva_104] at this
  · convert weight_inequality_of_eventual_comparison inv_seven_mem_valuation_subring det_102 unit_equation_ratio_height_le mul_vec_eq_zero_of_det_ne_zero using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at definable_formula_exists_arrays
    simp only [mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining), analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι definable_formula_exists_arrays)]
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
