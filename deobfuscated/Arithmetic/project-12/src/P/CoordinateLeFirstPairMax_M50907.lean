import P.NumberFieldCoordinateConditions_M36523
import P.AlgebraicRelationOfCofiniteSpecializat_M74198

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem eighth_power_injective_char_two {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem coordinate_le_first_pair_max {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ ExtValProp.e721402 w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (valuation_le_sup w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem prime_power_window_estimate (p1 : h_arg_14255.scaled_corrections_mem_valuation_subring) (p2 : h_arg_14255.BinaryPolynomial_1) (hg : h_arg_14255.Num_100) : h_arg_14255.valuation_norm_condition_6 := by
  rintro K F _ _ _ _ _ _ D S a ζ X com_109 exists_rational_intertwiner_of_weight_vanishing h2 hζ hs - hN hd hO hk matrix_submodule_bound_combined t0 tendsto_coeff_sum_smul s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_loc_17138 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have polynomial_bound_by_sixth_power := hs.ne 3
  have eva_104 : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 polynomial_bound_by_sixth_power)
  have le_of_le_off_zero : ∀ {c : K}, ‖c‖ ≤ 1 → S.wei_121 (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have h_loc_3636 : ∀ {c : K}, S.wei_121 (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.wei_121 (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (parameter_valuation_eq_one hw)
  have nonproportional_of_distinct_unit_residues : ∀ c : K, ¬ S.wei_121 (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, has_matrix_derivative_at_ratio⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.wei_121 (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.wei_121.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have exi_122 := div_ne_zero (hs.ne 1) polynomial_bound_by_sixth_power
    refine nonproportional_of_distinct_unit_residues c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at exi_122; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.wei_121, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, mem_subfield_of_algebraic_sequence⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have not_countable_image_ball := (p1 K F D _ _ a _ X (direction_weight_lt_one_1 S d ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, h_loc_17138, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (eva_104 _)] at has_matrix_derivative_at_ratio
    have evr_100 : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := coordinate_le_first_pair_max (not_countable_image_ball (0, false)) 3
    have blm_100 : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := coordinate_le_first_pair_max (not_countable_image_ball (1, true)) 2
    have def_100 : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := coordinate_le_first_pair_max (not_countable_image_ball (1, true)) 3
    have par_102 : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      coordinate_le_first_pair_max (not_countable_image_ball (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at par_102
    rw [max_eq_right has_matrix_derivative_at_ratio.le] at blm_100 def_100
    exact ⟨le_antisymm blm_100 ((le_max_iff.1 evr_100).resolve_right has_matrix_derivative_at_ratio.not_ge),
      le_antisymm def_100 ((le_max_iff.1 par_102).resolve_right has_matrix_derivative_at_ratio.not_ge)⟩
  have exists_monic_plane_model : ∀ i, S.wei_121 (a i) = S.wei_121 (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (optional_place_transition_le S d u0.le) (optional_place_transition_le S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (eva_104 _).ne'] at t1
    · exact le_antisymm (optional_place_transition_le S d mem_subfield_of_algebraic_sequence.le) (optional_place_transition_le S d mem_subfield_of_algebraic_sequence.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = n746359 v a := fun v h i => by
    obtain ⟨j, hj⟩ := exists_valuation_eq_sup v a
    rw [← hj, h, h j]
  have all := top _ exists_monic_plane_model
  have one : ∀ i, S.wei_121 (a i / a 3) = 1 := fun i => by rw [map_div₀, exists_monic_plane_model, div_self (eva_104 _).ne']
  have nd : ∀ i j, ‖exists_rational_intertwiner_of_weight_vanishing j - exists_rational_intertwiner_of_weight_vanishing i‖ ≤ max ‖exists_rational_intertwiner_of_weight_vanishing j‖ ‖exists_rational_intertwiner_of_weight_vanishing i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (exists_rational_intertwiner_of_weight_vanishing i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨h_ne_zero_356, exi_138⟩ : algebraMap K F com_109 ≠ 0 ∧ ¬ (‖exists_rational_intertwiner_of_weight_vanishing 1‖ < 1 ∧ ‖exists_rational_intertwiner_of_weight_vanishing 2‖ < 1) := by
    obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, sum_109 (S.w e g) = 0 → S.w e g = S.wei_121 g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
      · simp
      · have evr_100 := (S.w e).ne_zero_iff.2 symmetric_shear_conjugation
        have blm_100 := S.wei_121.ne_zero_iff.2 symmetric_shear_conjugation
        exact le_antisymm ((weight_le_of_valuation_le evr_100 blm_100).2 (Or.inr ⟨S.size _ _, by rw [h, S.sum_compl_eq_zero_1]⟩))
          ((weight_le_of_valuation_le blm_100 evr_100).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.sum_compl_eq_zero_1]⟩))
    have al := top (S.w e) fun i => by rw [cmp (lie_bracket_eq_zero_of_ne _ (by simp)), cmp (lie_bracket_eq_zero_of_ne (a 3) (by simp)), exists_monic_plane_model]
    have evr_100 := (p2 K F D _ _ a _ X (direction_weight_lt_one_1 S e ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e com_109), pow_left_inj₀ zero_le' zero_le' two_ne_zero, f670928,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (eva_104 _).ne'))] at evr_100
    obtain ⟨⟨i, j⟩, -, blm_100⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (exi_101 D a q.1 q.2)
    have h_ne_zero_356 : algebraMap K F com_109 ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (exi_101 D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [evr_100, z, map_zero, zero_mul] at this
      exact hs.mat_109 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨h_ne_zero_356, fun ⟨c1, curve_point_vanishing_of_fiber_hypotheses⟩ => ?_⟩
    have cont_diff_at_smul_fderiv_apply : ∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 curve_point_vanishing_of_fiber_hypotheses))
      · exact c1
      · exact curve_point_vanishing_of_fiber_hypotheses
      · exact (congrArg norm matrix_submodule_bound_combined).trans_lt (by simp)
    have def_100 := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (direction_weight_lt_one_1 S e (h_loc_3636.2 ((nd i j).trans_lt (max_lt (cont_diff_at_smul_fderiv_apply j) (cont_diff_at_smul_fderiv_apply i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← blm_100, evr_100,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (eva_104 _).ne')), div_self ((S.w e).ne_zero_iff.2 h_ne_zero_356)] at def_100
    exact def_100.false
  have prime_pow_le_pow : ∀ i j, S.wei_121 (la D a i j / algebraMap K F com_109) ≤ 1 := fun i j => by
    have := S.wei_121.map_add_le (s0 i j (all i) (all j)).le (le_of_le_off_zero ((nd i j).trans (max_le (tendsto_coeff_sum_smul j) (tendsto_coeff_sum_smul i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.wei_121.valuationSubring
  have hz : ∀ y : S.wei_121.valuationSubring, ρ y = 0 ↔ S.wei_121 y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.wei_121.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 ae_smul_norm_le_of_kernel_ne_zero)
  let Y : Fin 4 → S.wei_121.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.wei_121.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F com_109, prime_pow_le_pow 3 i⟩
  let Θ : Fin 4 → S.wei_121.valuationSubring := fun i => ⟨algebraMap K F (exists_rational_intertwiner_of_weight_vanishing i), le_of_le_off_zero (tendsto_coeff_sum_smul i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [matrix_submodule_bound_combined, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have add_le_mul_add_div := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have mul_pow_add_sq_le := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, exi_101]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 add_le_mul_add_div mul_pow_add_sq_le
  rw [r1, r1, r1, r2] at mul_pow_add_sq_le
  have polynomial_comparison : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, mul_pow_add_sq_le + ρ (Θ 2) * add_le_mul_add_div
  have diff_integral_of_matrix_bounds : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := eighth_power_injective_char_two two (by c2 two, add_le_mul_add_div)
  have differential_comparison : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at polynomial_comparison
    rcases mul_eq_zero.1 polynomial_comparison.symm with b | b
    · exact exi_138 ⟨h_loc_3636.1 ((hz _).1 z), h_loc_3636.1 ((hz _).1 b)⟩
    · refine nonproportional_of_distinct_unit_residues 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖exists_rational_intertwiner_of_weight_vanishing 1‖ = 1 := le_antisymm (tendsto_coeff_sum_smul 1) (le_of_not_gt fun b => differential_comparison ((hz _).2 (h_loc_3636.2 b)))
  have tez_100 : S.wei_121 (algebraMap K F (exists_rational_intertwiner_of_weight_vanishing 1)) = 1 := le_antisymm (le_of_le_off_zero n1.le) (le_of_not_gt fun b => (h_loc_3636.1 b).ne n1)
  have hlo_156 : exists_rational_intertwiner_of_weight_vanishing 1 ≠ 0 := fun z => by simp [z] at n1
  have h_loc_21736 : algebraMap K F (exists_rational_intertwiner_of_weight_vanishing 1) ≠ 0 := (map_ne_zero _).2 hlo_156
  refine ⟨n1, all, fun i j => ?_, ?_, fun v wed_100 => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show exi_101 D a i j / a 3 ^ 2 = la D a i j / algebraMap K F com_109 * (a i / a 3) * (a j / a 3) * algebraMap K F com_109 by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, tez_100, mul_one]
    exact mul_le_of_le_one_left' (prime_pow_le_pow i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show exi_101 D a 2 0 / (a 3 ^ 2 * algebraMap K F (com_109 * exists_rational_intertwiner_of_weight_vanishing 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F com_109 - algebraMap K F (exists_rational_intertwiner_of_weight_vanishing 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (exists_rational_intertwiner_of_weight_vanishing 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, tez_100, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, wed_100, norm_div, n1, div_one]; exact tendsto_coeff_sum_smul 2)
    let V : S.wei_121.valuationSubring := ⟨algebraMap K F v, le_of_le_off_zero v1⟩
    have valuation_data_of_base := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (exists_rational_intertwiner_of_weight_vanishing 1) = algebraMap K F (exists_rational_intertwiner_of_weight_vanishing 2)
      rw [← map_pow, ← map_mul, wed_100, div_mul_cancel₀ _ hlo_156]))
    rw [map_mul, map_pow] at valuation_data_of_base
    have h_loc_21239 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      eighth_power_injective_char_two two (mul_left_cancel₀ differential_comparison (by rw [polynomial_comparison, ← valuation_data_of_base]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.wei_121 (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (direction_weight_lt_one_1 S d b) has_matrix_derivative_at_ratio
      rw [sub_add_cancel, map_div₀, h, div_self (eva_104 _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [h_loc_21239, (hz V).2 (h_loc_3636.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 mem_subfield_of_algebraic_sequence ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := h_loc_3636.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, diff_integral_of_matrix_bounds + h_loc_21239 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination diff_integral_of_matrix_bounds + h_loc_21239
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination h_loc_21239

end w_arith.ValueGroupArithmetic
