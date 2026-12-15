import P.AffineLieDomainMap_M21839

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound DerivationEmbeddingInvariance not_mem_of_residue_relations satisfies_hypersurface_equations)
variable {g r : ℕ}

lemma congruent_iff_map_zmod_eq {G N : ℕ} {A B : upper_half_plane_relation G ℤ} : congruent_at_prime N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma pairing_congruent_mod_level {G N : ℕ} {a : upper_half_plane_relation G ℤ} (h : congruent_at_prime N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : IntegralLieBracketBasis G) :
    ∃ n, map_aeval_eq_zero_of_ker_le (a *ᵥ x) (a *ᵥ y) = map_aeval_eq_zero_of_ker_le x y + N * n := by
  obtain ⟨C, hC⟩ := congruent_iff_eq_add_smul.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma exists_right_inverse_mod {G N : ℕ} {a : upper_half_plane_relation G ℤ} (h : congruent_at_prime N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', congruent_at_prime N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [congruent_iff_map_zmod_eq, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, congruent_iff_map_zmod_eq.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma projection_mul_vec_2 (a : upper_half_plane_relation (g + r) ℤ) (c : IntegralLieBracketBasis g) : pp (a *ᵥ det_rename_update_eq_update_row c) = algebraic_descent_of_valuation_tests a *ᵥ c := by
  ext i
  change ∑ j, a (spe_100 g r (.inl i)) j * det_rename_update_eq_update_row c j = ∑ j, algebraic_descent_of_valuation_tests a i j * c j
  rw [← (spe_100 g r).sum_comp, Fintype.sum_sum_type]
  simp only [det_rename_update_eq_update_row, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma dvd_mul_vec_of_dvd_entries_1 {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : upper_half_plane_relation (g + r) ℤ}
lemma wt_mul_vec_eq (h : lie_coordinate_transform L a) (x : IntegralLieBracketBasis (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma dvd_low_coordinate_sub (h : lie_coordinate_transform L a) (j : Fin r) (i : power_series_order_ideal (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := exists_right_inverse_mod h.2.1
  obtain ⟨C, hC⟩ := congruent_iff_eq_add_smul.1 ha
  refine dvd_coeff_of_dvd_chart (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := pairing_congruent_mod_level h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : map_aeval_eq_zero_of_ker_le (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = map_aeval_eq_zero_of_ker_le (a' *ᵥ z) (low ℤ g j) := by
    simp only [weighted_dot_difference, wt_mul_vec_eq h, exists_polynomial_subspace_bound, lower_weight_zero, linearized_chart_zero, dotProduct_zero]
  rw [e, linearized_chart_sub_left, linearized_chart_sub_right, hn, t, linearized_chart_zsmul_left, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma complex_adjoint_formula (h : lie_coordinate_transform L a) (x : IntegralLieBracketBasis (g + r)) (i : power_series_order_ideal g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (spe_100 g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((dvd_low_coordinate_sub h j (spe_100 g r (.inl i))).trans (dvd_of_eq ?_))
    simp [low_eq_single]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma weight_iff_bounded_multiple {x : IntegralLieBracketBasis (g + r)} : PolarizedPeriodData L x ↔ ∃ (o : analytic_index_space r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • mem_zero_locus_iff o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← cast_zero_locus_index] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, weighted_idempotent_presentation g (μ • mem_zero_locus_iff o) (.inr (Fin.natAdd g j)) = μ * mem_zero_locus_iff o j := fun j => congrFun (weight_presentation_eq_self (g := g) (μ • mem_zero_locus_iff o)) j
    exact ⟨weighted_idempotent_presentation g (μ • mem_zero_locus_iff o), ⟨o, μ, h1, fun j => by rw [e, ← cast_zero_locus_index]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma polarized_period_of_weight_eq {x y : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData L x) (e : wt y = wt x) : PolarizedPeriodData L y := weight_iff_bounded_multiple.2 (e ▸ weight_iff_bounded_multiple.1 h)
lemma polarized_period_of_weight_zero {x : IntegralLieBracketBasis (g + r)} (e : wt x = 0) : PolarizedPeriodData L x := weight_iff_bounded_multiple.2 ⟨none, 0, by simp, by simp [e]⟩
lemma weighted_period_translation {F : Type} [Field F] {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F} (S : WeightedIrreducibilityBounds (2 * L) ζ u) (h : lie_coordinate_transform L a) (y : IntegralLieBracketBasis (g + r))
    (c : IntegralLieBracketBasis g) : u (a *ᵥ (det_rename_update_eq_update_row ((L : ℤ) • c) + y)) = ζ (map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row ((L : ℤ) • c)) y) * AffineLieDomainMap ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := congruent_iff_eq_add_smul.1 h.1
  obtain ⟨n, hn⟩ := pairing_congruent_mod_level h.2.1 (det_rename_update_eq_update_row ((L : ℤ) • c)) y
  have p : pp (a *ᵥ det_rename_update_eq_update_row ((L : ℤ) • c) - det_rename_update_eq_update_row ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, projection_mul_vec_2, projection_embedding_eq_self, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.addition_formula_derivatives (det_rename_update_eq_update_row ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, wt_mul_vec_eq h, sub_self])
  rw [linearized_chart_add_right, linearized_chart_reindex, p, linearized_chart_sub_left, hn] at this
  rw [mulVec_add, AffineLieDomainMap, ← mul_assoc, ← S.pure.normalized_inverse_data_add_1, linearized_chart_skew (det_rename_update_eq_update_row _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine theta_periodic S.pure (map_aeval_eq_zero_of_ker_le (C *ᵥ c) c + n) ?_
  rw [linearized_chart_zsmul_left, linearized_chart_zsmul_left, chart_pairing_zsmul_right]; push_cast; ring
end

theorem valuation_of_number_field_condition (H : valuation_condition_on_number_field) : hypersurface_number_field_valuation_bound := by
  intro g r M L c₀ hM hL T hT κ O a b v1 h_loc_6561 G ha hb e
  obtain ⟨h_loc_22997, matrix_entries_linear⟩ := valuation_eq_one_of_mul O.valuation (valuation_nat_cast_eq_one_of_base_mem _ M) (valuation_nat_cast_eq_one_of_base_mem _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have com_109 : k ≠ 0 := by rintro rfl; simp [hk] at h_loc_22997
  have h_loc_19327 : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (valuation_eq_one_of_mul O.valuation (by simpa using valuation_nat_cast_eq_one_of_base_mem O.valuation 2) (valuation_nat_cast_eq_one_of_base_mem _ (2 * k)) (by
    rw [← h_loc_22997, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := lattice_polynomial_bounds H h_loc_19327 hT (base_coordinate_ne_zero_2 G)
  have ga := idempotent_coordinate_valuation H hT hk com_109 v2 G h_loc_19327
  have hP := hypersurface_equation_bound h_loc_19327
  generalize lattice_span_locus_mono L c₀ T = u at e S ga ⊢
  generalize not_mem_of_residue_relations (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := valuation_theta_factor_eq_one v S.pure (by omega)
  have extension_set_of_finset : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have integer_ring_criterion_of_saturation : IsCoprime (L : ℤ) 4 := by simpa using extension_set_of_finset.pow_right (n := 2)
  have h_loc_8892 : IsCoprime (L : ℤ) 16 := by simpa using extension_set_of_finset.pow_right (n := 4)
  have wei_121 : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, wt_mul_vec_eq ha, wt_mul_vec_eq hb, sub_self]
  have s1 : ∀ x, PolarizedPeriodData L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : IntegralLieBracketBasis (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : WeightedIrreducibilityBounds (2 * L) ζ' u' := WeightedIrreducibilityBounds.exi_108 v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine affine_lie_of_weight_sub_eq_zero L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (wei_121 x) (κ := ρ ⟨κ, h_loc_6561.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((residue_mul_eq_zero_of_gap_relations v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((residue_mul_eq_zero_of_gap_relations v _).1 this).ne v2
    · refine root_of_unity_eq_one v matrix_entries_linear ?_ ((residue_mul_eq_zero_of_gap_relations v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← theta_nat_mul S.pure, ← zeta_period_multiple_eq_one S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (theta_character_is_unit S''.pure (map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← weighted_period_translation S'' ha, ← weighted_period_translation S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (residue_mul_eq_zero_of_gap_relations v _).2 (e _ (polarized_period_of_weight_eq hx (by simp)))
  have s2 : ∀ x, PolarizedPeriodData L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => dvd_mul_vec_of_dvd_entries_1 fun i =>
    h_loc_8892.symm.mul_dvd (by
      have := dvd_sub (complex_adjoint_formula ha x i) (complex_adjoint_formula hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have mul_vec_eq_zero_of_det_ne_zero : ∀ x, PolarizedPeriodData L x → u (a *ᵥ x) = ζ (map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.addition_formula_derivatives (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (wei_121 x), add_sub_cancel]
  have auxiliary_polynomial_substitution_1 : ∀ x y, ∃ n : ℤ, map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = map_aeval_eq_zero_of_ker_le (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      map_aeval_eq_zero_of_ker_le (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := pairing_congruent_mod_level ha.2.1 x y
    obtain ⟨n', hn'⟩ := pairing_congruent_mod_level hb.2.1 x y
    have t := weighted_dot_difference (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [wei_121, wei_121, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [linearized_chart_sub_left, linearized_chart_sub_right, linearized_chart_skew (b *ᵥ x) (a *ᵥ y), linearized_chart_skew (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = map_aeval_eq_zero_of_ker_le (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [weighted_dot_difference, wei_121, wt_mul_vec_eq hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have determinant_product_equations_of_pos : ∀ x, PolarizedPeriodData L x → v (ζ (map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : PolarizedPeriodData L (x + (2 * L : ℤ) • det_rename_update_eq_update_row m) := polarized_period_of_weight_eq hx (by rw [map_add, map_smul, weight_extension_eq_zero, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := dvd_mul_vec_of_dvd_entries_1 (complex_adjoint_formula hb (det_rename_update_eq_update_row m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • det_rename_update_eq_update_row m))) = 1 := by
      have := S.addition_formula_derivatives (b *ᵥ x + (2 * L : ℤ) • det_rename_update_eq_update_row m) (d := (2 * L : ℤ) • (b *ᵥ det_rename_update_eq_update_row m - det_rename_update_eq_update_row m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, wt_mul_vec_eq hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ det_rename_update_eq_update_row m =
        b *ᵥ x + (2 * L : ℤ) • det_rename_update_eq_update_row m + (2 * L : ℤ) • (b *ᵥ det_rename_update_eq_update_row m - det_rename_update_eq_update_row m) by module, this, map_mul, z, hm, one_mul]
    rw [mul_vec_eq_zero_of_det_ne_zero _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨power_growth_estimate_of_le_pow, h2⟩ := s2 (det_rename_update_eq_update_row m) (polarized_period_of_weight_zero (weight_extension_eq_zero m))
    obtain ⟨polynomial_bound_by_sixth_power, h3⟩ := auxiliary_polynomial_substitution_1 (det_rename_update_eq_update_row m) x
    have p1 := pr x (det_rename_update_eq_update_row m) (weight_extension_eq_zero m)
    have p2 := pr (det_rename_update_eq_update_row m) (det_rename_update_eq_update_row m) (weight_extension_eq_zero m)
    rw [h1, linearized_chart_zsmul_left] at p1
    rw [h2, linearized_chart_zsmul_left] at p2
    rw [p1, h1, h2, linearized_chart_zsmul_left, chart_pairing_zsmul_right] at h3
    rwa [theta_periodic S.pure (b := map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * map_aeval_eq_zero_of_ker_le n1 (pp (b *ᵥ det_rename_update_eq_update_row m)) - 16 * L * map_aeval_eq_zero_of_ker_le power_growth_estimate_of_le_pow n1 + 2 * L * polynomial_bound_by_sixth_power +
      2 * L * map_aeval_eq_zero_of_ker_le power_growth_estimate_of_le_pow (pp (b *ᵥ det_rename_update_eq_update_row m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • det_rename_update_eq_update_row m) - b *ᵥ (x + (2 * L : ℤ) • det_rename_update_eq_update_row m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ det_rename_update_eq_update_row m - b *ᵥ det_rename_update_eq_update_row m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [chart_pairing_add_left, linearized_chart_add_right, linearized_chart_zsmul_left, chart_pairing_zsmul_right, p1, p2, h3]; ring)] at this
  have h_mem_1338 : v (κ - 1) < 1 := by
    have := determinant_product_equations_of_pos 0 (polarized_period_of_weight_zero (map_zero _))
    rwa [mulVec_zero (A := b), linearized_chart_zero, S.pure.z0, Valuation.map_sub_swap] at this
  have det_102 : ∀ x, PolarizedPeriodData L x → ζ (map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    root_of_unity_eq_one v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, matrix_entries_linear])
      (by rw [← theta_nat_mul S.pure, ← zeta_period_multiple_eq_one S.pure (map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (determinant_product_equations_of_pos x hx) h_mem_1338)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [root_of_unity_eq_one v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn h_mem_1338, mul_vec_eq_zero_of_det_ne_zero x hx, det_102 x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = mem_zero_locus_iff o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => dvd_mul_vec_of_dvd_entries_1 fun i => by
    have := s1 ((4 : ℤ) • x) (weight_iff_bounded_multiple.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact integer_ring_criterion_of_saturation.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = mem_zero_locus_iff o → (L : ℤ) ∣ map_aeval_eq_zero_of_ker_le (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := det_102 ((4 : ℤ) • x) (weight_iff_bounded_multiple.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, linearized_chart_zsmul_left, chart_pairing_zsmul_right] at this
    rw [← int_cast_matrix_mul S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : power_series_order_ideal (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = spe_100 g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (spe_100 g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : IntegralLieBracketBasis (g + r)) = mem_zero_locus_iff o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := exists_single_preimage j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (spe_100 g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (wei_121 _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := exists_single_preimage j
  have coordinate_exponent_2 : wt (weighted_idempotent_presentation g (mem_zero_locus_iff o')) = mem_zero_locus_iff o' := weight_presentation_eq_self _
  have lo : (L : ℤ) ∣ map_aeval_eq_zero_of_ker_le (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ weighted_idempotent_presentation g (mem_zero_locus_iff o')) := by
    by_cases c : wt (Pi.single p 1 : IntegralLieBracketBasis (g + r)) = mem_zero_locus_iff o'
    · have := t2 o' _ c
      rw [weighted_dot_difference, wei_121, wt_mul_vec_eq hb, hn, linearized_chart_zsmul_left, zero_dotProduct] at this ⊢
      rw [c] at this; rw [coordinate_exponent_2]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨h_arg_10390, h''⟩ : ∃ h_arg_10390, wt (Pi.single p 1 + weighted_idempotent_presentation g (mem_zero_locus_iff o')) = mem_zero_locus_iff h_arg_10390 := by
      rw [map_add, coordinate_exponent_2]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := exists_coordinate_sum_of_two_singletons (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨bracket_quadratic_form_le, h1⟩ := t2 _ _ h''
    obtain ⟨definable_formula_exists_arrays, h2⟩ := t2 _ _ ho
    obtain ⟨eva_104, h3⟩ := t2 _ _ coordinate_exponent_2
    obtain ⟨definable_exists_finite_coefficient_data, h4⟩ := auxiliary_polynomial_substitution_1 (weighted_idempotent_presentation g (mem_zero_locus_iff o')) (Pi.single p 1)
    rw [hn, chart_pairing_zsmul_right] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, chart_pairing_add_left, linearized_chart_add_right, linearized_chart_add_right, h2, h3, h4] at h1
    exact extension_set_of_finset.dvd_of_dvd_mul_left ⟨bracket_quadratic_form_le - definable_formula_exists_arrays - eva_104 + map_aeval_eq_zero_of_ker_le (pp (a *ᵥ weighted_idempotent_presentation g (mem_zero_locus_iff o') - b *ᵥ weighted_idempotent_presentation g (mem_zero_locus_iff o'))) n - 32 * L * definable_exists_finite_coefficient_data,
      by linear_combination h1⟩
  rw [weighted_dot_difference, wei_121, wt_mul_vec_eq hb, hn, linearized_chart_zsmul_left, zero_dotProduct, coordinate_exponent_2, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end is_admissible_matrix.ArithmeticMatrixTheory
