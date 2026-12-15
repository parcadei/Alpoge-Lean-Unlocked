import P.NormKroneckerEqMul_M15545
import P.BoundedProductRing_M98623

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations eval_valuation_subring_compatibility exists_residue_specialization)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion)
variable {g r : ℕ}

lemma exists_maximal_valuation_coordinate_2 {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have mem_zero_locus_iff : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k padic_field_derivation top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast padic_field_derivation j) (by exact_mod_cast padic_field_derivation i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (mem_zero_locus_iff _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (padic_field_derivation i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (mem_zero_locus_iff _) (hz i).le le
  obtain ⟨V, hV, h_loc_15536, hl⟩ := exists_dominating_valuation_subring R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (valuation_monomial h_loc_15536 (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (valuation_monomial h_loc_15536 eq'.le) (valuation_monomial h_loc_15536 eq'.ge)
  have spe_100 : k' * D j = k j * D' := zpow_right_injective₀ (mem_zero_locus_iff _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have finite_prime_condition_of_max_valuation_diff : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, spe_100])
  have integral_polynomial_hypothesis_of_aux_conditions : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, finite_prime_condition_of_max_valuation_diff, div_self (zpow_pos (mem_zero_locus_iff V) _).ne']
  refine ⟨m', D j, k j, padic_field_derivation j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, integral_polynomial_hypothesis_of_aux_conditions, inv_one]
  · rw [c, map_zero] at integral_polynomial_hypothesis_of_aux_conditions; exact zero_ne_one integral_polynomial_hypothesis_of_aux_conditions

theorem exists_summable_local_majorant (sys : valuation_condition_on_number_field) (act : coefficient_transformation_condition) (finite_family_of_valuation_bound : hypersurface_number_field_valuation_condition) (H : scalar_extension_condition_1.valuation_power_relation_over_basis) : local_field_valuation_condition := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt matrix_relation_of_mem t0 v1 hw mm hO hz exists_rational_intertwiner_of_weight_vanishing ex
  have h := D.mod
  obtain ⟨κ, h_ne_zero_319, hκ, v2, -, infinite_place_nat_cast_5⟩ := norm_kronecker_eq_mul lw.1 v1
  obtain ⟨c, hs⟩ := finite_family_of_valuation_bound g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have h_loc_19327 := hL.pos
  have eq_of_power_products_eq : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, infinite_place_nat_cast_5, one_mul, one_pow]
  have symmetric_shear_conjugation : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ mem_valuation_subring_of_over T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ mem_valuation_subring_of_over T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ BoundedProductRing (G.K L T ξ) ev w := fun i => mem_bounded_product_of_nat_mul infinite_place_nat_cast_5 (h.hs i).1
  have h_loc_6950 : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, PolarizedPeriodData L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, PolarizedPeriodData L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have definable_of_reindexed_polynomials := section_mem_of_projective_image h
  have exists_uniform_fixed_space_bounds := scalar_extension_condition_1.coordinate_mem_generated T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := polarized_period_of_weight_eq hy (wt_mul_vec_eq ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (hU y hy 0 (.inl rfl)).1
    have a2 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have bracket_quadratic_form_le := mem_of_nat_mul_mem symmetric_shear_conjugation a1
    have definable_formula_exists_arrays := mem_of_nat_mul_mem symmetric_shear_conjugation a2
    have evr_100 := (gt.2 y hy).1
    have blm_100 := (gt.2 _ hy').2
    rw [scalar_extension_condition_1.residue_congr_mul _ (pow_mem exists_uniform_fixed_space_bounds e) bracket_quadratic_form_le, scalar_extension_condition_1.valuation_bound_of_curve_expansion _ exists_uniform_fixed_space_bounds, mul_right_inj' (pow_ne_zero e t0)] at evr_100
    rw [scalar_extension_condition_1.residue_congr_mul _ (pow_mem exists_uniform_fixed_space_bounds e) definable_formula_exists_arrays, scalar_extension_condition_1.valuation_bound_of_curve_expansion _ exists_uniform_fixed_space_bounds, mul_right_inj' (pow_ne_zero e t0)] at blm_100
    have := valuation_eval_lt_one (map_mem_filtration_of_weight_le hO) exists_rational_intertwiner_of_weight_vanishing (sub_mem (mem_bounded_product_of_nat_mul eq_of_power_products_eq a1) (mul_mem (pow_mem (x _) k) (mem_bounded_product_of_nat_mul eq_of_power_products_eq a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (h_loc_6950 _) k) (e2 _ hy'))) (sub_mem bracket_quadratic_form_le (mul_mem (pow_mem (definable_of_reindexed_polynomials _) k) definable_formula_exists_arrays)) (hk y hy)
    rwa [scalar_extension_condition_1.val_sub_1 _ bracket_quadratic_form_le (mul_mem (pow_mem (definable_of_reindexed_polynomials _) k) definable_formula_exists_arrays), scalar_extension_condition_1.residue_congr_mul _ (pow_mem (definable_of_reindexed_polynomials _) k) definable_formula_exists_arrays,
      scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (definable_of_reindexed_polynomials _), h.eval_eq_quadratic_remainder, evr_100, blm_100] at this
  · obtain ⟨N', s, hs, padic_value_prime_zpow, hH, hq⟩ := mm
    refine ⟨N', s, hs, padic_value_prime_zpow, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, eva_110, int_109, hρ, -⟩ := D.ty
    obtain ⟨Q, -, complex_auxiliary_function_1⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, auxiliary_polynomial_substitution_1⟩ := ok L hL
    obtain ⟨S0, is_compatible_lie_extension⟩ := lattice_polynomial_bounds sys h_loc_19327.ne' hT n0
    have S1 : WeightedIrreducibilityBounds (2 * L) (G.ζ L) (G.U' L) := WeightedIrreducibilityBounds.exi_108 G.j G.j.injective (by
      simpa only [root, fun a => (auxiliary_polynomial_substitution_1 a).2] using S0)
    have exists_symplectic_action_with_shift : polynomial_family_relation (2 * L) (G.U' L) := fun a => (is_compatible_lie_extension a).imp fun m hm c => hm (by rw [← (auxiliary_polynomial_substitution_1 _).2, c, map_zero])
    have residue_subspace_element : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.eval_eq_quadratic_remainder, c, scalar_extension_condition_1.place_val_zero])
    have par_102 : PolarizedPeriodData L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have h_loc_4862 : ∀ η, PolarizedPeriodData L ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η) := fun η =>
      polarized_period_of_weight_eq par_102 (by rw [map_add, map_smul wt (2 * L : ℤ), weight_extension_eq_zero, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, weight_add⟩ := weight_iff_bounded_multiple.1 par_102
    have := is_local_ring_bounded_inter (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, BoundedProductRing (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : IntegralLieBracketBasis g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.coordinate_field_condition_matrix V.valuation exists_symplectic_action_with_shift (by omega) (valuation_eq_one_of_close_to_nonzero_scalar V (ofNat_mem V 2)
        (hV ⟨mem_bounded_product_of_nat_mul (k := 2) (by simpa using v2) (by simpa using one_mem (mem_valuation_subring_of_over T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • det_rename_update_eq_update_row c + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • det_rename_update_eq_update_row c + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o))
        obtain ⟨c', k, com_109, hk⟩ := exists_nonzero_lattice_multiple sys hT n0 hκ h_loc_19327.ne' h_ne_zero_319 o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • det_rename_update_eq_update_row (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o))) =
            V.valuation (ξ (I.u (o, c'))) := valuation_eq_of_pow_eq _ com_109 (G.j.injective (by
          rw [map_pow, map_pow, (auxiliary_polynomial_substitution_1 _).2, hk, ← eva_110]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • det_rename_update_eq_update_row c + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o) + (2 * L : ℤ) • det_rename_update_eq_update_row η =
          (L : ℤ) • det_rename_update_eq_update_row (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o) by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, int_109 _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          valuation_eq_one_of_close_to_nonzero_scalar V (hV ⟨x _, h_loc_6950 _⟩) (hV ⟨x _, h_loc_6950 _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', padic_field_derivation, hD⟩ := t.is_unit_of_specialized_block_matrix (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o))
        ((Valuation.ne_zero_iff _).2 residue_subspace_element) _ fun c => ⟨by
          simpa only [zero_locus_basepoint, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, projection_embedding_eq_self, weighted_idempotent_pp_zero, neg_zero, smul_zero, add_zero])
        (by rw [weight_add]; simp only [map_add, map_smul, map_neg, weight_extension_eq_zero, weight_presentation_eq_self]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos padic_field_derivation a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[matrix_submodule T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, exists_residue_specialization (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      eval_valuation_subring_compatibility T (G.K L T ξ) ev w (weighted_degree_sequence_condition.exi_101 O σ)}
    choose σ s1 s2 mul_vec_eq_zero_of_det_ne_zero using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, exists_rational_intertwiner_of_weight_vanishing⟩⟩
    obtain ⟨η, D', k, padic_field_derivation, f, f1, f2, pair_eq_code_of_equality, lie_generators_eq_smul⟩ := exists_maximal_valuation_coordinate_2 _ residue_subspace_element _ key (fun i : ι => weighted_degree_sequence_condition.exi_101 O (σ i))
      (fun i => le_trans inf_le_left (bounded_product_ring_le (generator_mem_automorphism_locus hO _) (mul_vec_eq_zero_of_det_ne_zero i))) (fun i => (valuation_comap_lt_one_iff_map_lt_one O _ _).2 (s2 i)) fun η D k hi => by
        have even_coordinate_form := (G.K L T ξ).div_mem (pow_mem (e2 _ (h_loc_4862 η)) D) (zpow_mem (h_loc_6950 I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η) ∈ BoundedProductRing (G.K L T ξ) ev w :=
          mem_bounded_product_of_nat_mul eq_of_power_products_eq (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (hU _ (h_loc_4862 η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ BoundedProductRing (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul residue_subspace_element (complex_auxiliary_function_1.trans (mul_comm _ _))]
            exact pow_mem (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨transcendence_basis_derivation_estimate H h hw hO even_coordinate_form (k := X ^ c * D + j) ?_ fun ρ t => ?_, even_coordinate_form⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := bounded_product_ring_le (generator_mem_automorphism_locus hO ρ) t
          rcases (((weighted_degree_sequence_condition.exi_101 O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((weighted_degree_sequence_condition.exi_101 O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (valuation_comap_lt_one_iff_map_lt_one O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, even_coordinate_form⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := bounded_product_ring_le (map_mem_filtration_of_weight_le hO) exists_rational_intertwiner_of_weight_vanishing
    refine ⟨η, D', k, ⟨padic_field_derivation, ?_⟩, hq a η D' k ha ⟨padic_field_derivation, ?_⟩⟩
    · rw [← map_pow, ← lie_generators_eq_smul, map_mul, map_zpow₀, valuation_eq_one_of_close_to_nonzero_scalar O (le f1.1) (le f2.1) (mul_inv_cancel₀ pair_eq_code_of_equality), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have add_le_pow_add_succ := mul_mem (pow_mem (matrix_relation_of_mem _ (h_loc_4862 η)).2 D') (pow_mem (definable_of_reindexed_polynomials I.z) j)
      have representation_mem_of_pair := mul_mem (pow_mem (pow_mem exists_uniform_fixed_space_bounds e) D') (pow_mem (definable_of_reindexed_polynomials I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← lie_generators_eq_smul, zpow_sub₀ residue_subspace_element, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (valuation_le_of_section_mul h hw f1.1 add_le_pow_add_succ representation_mem_of_pair e') (valuation_le_of_section_mul h hw f2.1 representation_mem_of_pair add_le_pow_add_succ (by rw [← e', inv_mul_cancel_left₀ pair_eq_code_of_equality]))
      rw [scalar_extension_condition_1.residue_congr_mul _ (pow_mem (matrix_relation_of_mem _ (h_loc_4862 η)).2 D') (pow_mem (definable_of_reindexed_polynomials I.z) j),
        scalar_extension_condition_1.residue_congr_mul _ (pow_mem (pow_mem exists_uniform_fixed_space_bounds e) D') (pow_mem (definable_of_reindexed_polynomials I.z) i), scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (matrix_relation_of_mem _ (h_loc_4862 η)).2,
        scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (pow_mem exists_uniform_fixed_space_bounds e), scalar_extension_condition_1.valuation_bound_of_curve_expansion _ exists_uniform_fixed_space_bounds, scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (definable_of_reindexed_polynomials _), scalar_extension_condition_1.valuation_bound_of_curve_expansion _ (definable_of_reindexed_polynomials _), h.eval_eq_quadratic_remainder,
        (gt.2 _ (h_loc_4862 η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end is_admissible_matrix.ArithmeticMatrixTheory
