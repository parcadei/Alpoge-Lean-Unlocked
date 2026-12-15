module

public import P.DiagonalBound_M89310
import P.MinpolyLogBound_M99728
import P.NormDiscriminantLe_M74247
import P.IntegerRingExtensionProperty_M31153
import P.DedekindLocalBoundConditionHolds_M47806
import P.Jump_M35996

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module Polynomial IntermediateField AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.intermediate_field_valuation_extension_condition

private theorem archimedean_weight_nonneg (z : ℂ) : 0 ≤ archimedean_weight z := by
  unfold archimedean_weight
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact dedekind_local_bound_condition_holds _ _
  · exact le_rfl

private theorem leading_coeff_mul_root_le_mahler_measure {p : ℂ[X]} {w : ℂ}
    (hw : p.IsRoot w) : ‖p.leadingCoeff‖ * ‖w‖ ≤ p.mahlerMeasure := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hw, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mul_comm]
  exact mul_le_mul (le_max_right _ _) (leadingCoeff_le_mahlerMeasure _) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

private theorem height_bound_of_linear_inequality {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (h_loc_25219 : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (h_loc_3471 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) exh_100
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left h_loc_25219 (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact h_loc_25219.trans (mul_le_mul_of_nonneg_left hA hK)

private theorem auxiliary_expression_le_growth_bound {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  have h := hL.1
  have h_loc_21473 := h.thousand_le_majorant r
  have hr : r + 2 ≤ G^[2] r := h.add_le_iterate_succ_of_le_iterate_2 2 r
  have rea_104 : r ^ 2 ≤ G^[3] r := h.pow_le_span_bounded_monomials (by omega) (by omega)
  have hs : (r + 1) * r ^ 2 ≤ G^[4] r := h.mat_101 (h.up (i := 2) (by omega) (by norm_num)) rea_104
  have hA : r * ((r + 1) * r ^ 2) ≤ G^[5] r := h.mat_101 (h.up (i := 2) (by omega) (by norm_num)) hs
  have abv_100 : 6 * (r * ((r + 1) * r ^ 2)) ≤ G^[6] r :=
    h.mat_101 (h.up (i := 2) (by omega) (by norm_num)) hA
  have blo_104 : 6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G^[7] r :=
    h.lev_100 abv_100 (h.up (i := 2) (by omega) (by norm_num))
  have hg : 6 * (r * ((r + 1) * r ^ 2)) + 6 + r ≤ G^[8] r :=
    h.lev_100 blo_104 (h.up (i := 2) (by omega) (by norm_num))
  have hC := h.apply_le_iterate_succ hg
  have hf : r.factorial + r ^ 2 ≤ G^[4] r :=
    h.lev_100 (h.factorial_mul_exp_pow_le (by omega)) rea_104
  have hS := h.lev_100 (h.up hf (by norm_num)) hC
  have hN := h.mat_101 (h.up hs (by norm_num)) hS
  exact ⟨hL.le blo_104 (by norm_num),
    hL.le (h.pow_le_span_bounded_monomials (h.up (i := 2) (by omega) (by norm_num)) hN) (by norm_num)⟩

theorem intermediate_field_polynomial_condition_58 : number_field_coefficient_condition_4 := by
  intro G G' hL h_loc_1282 r f c hf exists_weighted_homogeneous_monic_relation hdisc hc h_loc_16502 h_loc_22908
  obtain ⟨h_le_5336, h_loc_18399⟩ := auxiliary_expression_le_growth_bound hL r
  set J := 6 * (r * ((r + 1) * r ^ 2)) + 6 with blo_104
  set N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) with hN
  have h_le_5345 : (1 : ℝ) ≤ G' r := by
    exact_mod_cast hL.le (le_trans (by norm_num) (hL.1.thousand_le_majorant r)) (by norm_num)
  set p := f.map (Int.castRingHom ℂ) with hp
  have eq_zero_of_rat_mul_integral : f ≠ 0 := hf.ne_zero
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 eq_zero_of_rat_mul_integral
  have first_period_eq : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have h_loc_19332 := minpoly_log_bound f hf eq_zero_of_rat_mul_integral
  rcases p.roots.empty_or_exists_mem with hr0 | ⟨z₀, hz₀⟩
  · rw [← hp, hr0, Multiset.map_zero, Multiset.sum_zero, mul_zero,
      Real.log_nonpos_iff first_period_eq.le] at h_loc_19332
    exact h_loc_19332.trans h_le_5345
  have scaled_root_bound (w : ℂ) : w ∈ p.roots ↔ aeval w f = 0 := by
    rw [mem_roots hp0, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  have halg (w : ℂ) (hw : aeval w f = 0) : IsAlgebraic ℚ w :=
    ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 eq_zero_of_rat_mul_integral,
      by rwa [aeval_map_algebraMap]⟩
  have h_loc_22542 (w : ℂ) (hw : aeval w f = 0) : (minpoly ℚ w).natDegree ≤ f.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ w ?_)
      ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 eq_zero_of_rat_mul_integral)
    rwa [aeval_map_algebraMap]
  obtain ⟨β, hβ, hmax⟩ := p.roots.toFinset.exists_max_image archimedean_weight
    ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  have h_loc_10407 : aeval β f = 0 := (scaled_root_bound β).1 (Multiset.mem_toFinset.1 hβ)
  have h_loc_11640 : IsIntegral ℚ β := (halg β h_loc_10407).isIntegral
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional h_loc_11640
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ β with hx
  have h_loc_19600 : ht x = archimedean_weight β := by simp only [hx, archimedean_weight, halg β h_loc_10407, ↓reduceDIte]
  have key (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) : aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have hxf : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← key, hx, AdjoinSimple.algebraMap_gen ℚ β, h_loc_10407, map_zero]
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank h_loc_11640]
    exact h_loc_22542 β h_loc_10407
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have h_loc_21440 : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have h_loc_6347 : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 eq_zero_of_rat_mul_integral)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    h_loc_6347.trans (h_loc_21440 ▸ leadingCoeff_le_mahlerMeasure p)
  have hD0 : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 eq_zero_of_rat_mul_integral)) hdisc
  have hH := h_loc_1282 (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x (c * f.leadingCoeff * f.discr) hD0
    (Dvd.intro_left c (mul_assoc _ _ _).symm) hxf fun i hi => h_loc_22908 i (hi.trans_le h_le_5336)
  have h_loc_23865 : adjoin ℚ {f.leadingCoeff • x} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hxy : x ∈ adjoin ℚ {f.leadingCoeff • x} := by
      have hx' : x = ((f.leadingCoeff : ℚ⟮β⟯))⁻¹ * (f.leadingCoeff • x) := by
        rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
          (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 eq_zero_of_rat_mul_integral)), one_mul]
      have h := mul_mem (inv_mem (intCast_mem (adjoin ℚ {f.leadingCoeff • x}) f.leadingCoeff))
        (mem_adjoin_simple_self ℚ (f.leadingCoeff • x))
      rwa [← hx'] at h
    refine adjoin_simple_le_iff.2 hxy (algebra_adjoin_le_adjoin ℚ _ ?_)
    rw [hx, ← adjoin.powerBasis_gen h_loc_11640, (adjoin.powerBasis h_loc_11640).adjoin_gen_eq_top]
    trivial
  have hF := integer_ring_extension_property ℚ⟮β⟯ (f.leadingCoeff • x) p.mahlerMeasure hM1
    (isIntegral_leadingCoeff_smul f x hxf) h_loc_23865 fun φ => by
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← h_loc_21440]
      exact leading_coeff_mul_root_le_mahler_measure
        ((mem_roots hp0).1 ((scaled_root_bound _).2 (by rw [key, hxf, map_zero])))
  have hh : 0 ≤ archimedean_weight β := archimedean_weight_nonneg β
  have hS : ∀ w ∈ p.roots, ((minpoly ℚ w).natDegree : ℝ) * archimedean_weight w ≤ r * archimedean_weight β :=
    fun w hw => mul_le_mul (by exact_mod_cast (h_loc_22542 w ((scaled_root_bound w).1 hw)).trans exists_weighted_homogeneous_monic_relation)
      (hmax w (Multiset.mem_toFinset.2 hw)) (archimedean_weight_nonneg w) (Nat.cast_nonneg _)
  have hsum := Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hS)
  have hcard : ((p.roots.map fun z => ((minpoly ℚ z).natDegree : ℝ) * archimedean_weight z).card : ℝ) ≤
      r := by
    rw [Multiset.card_map]
    exact_mod_cast (card_roots' p).trans (natDegree_map_le.trans exists_weighted_homogeneous_monic_relation)
  have h_loc_25219 : Real.log p.mahlerMeasure ≤ (r + 1) * r ^ 2 * ht x := by
    rw [h_loc_19600]
    calc Real.log p.mahlerMeasure ≤ ((f.natDegree : ℝ) + 1) * (_ • (r * archimedean_weight β)) :=
          h_loc_19332.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (r + 1) * (r * (r * archimedean_weight β)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right exists_weighted_homogeneous_monic_relation 1)
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by positivity)
      _ = (r + 1) * r ^ 2 * archimedean_weight β := by ring
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 h_loc_16502)
  have h_le_6487 : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have h_loc_21374 : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have h_loc_21625 : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (h_loc_21440 ▸ leadingCoeff_le_mahlerMeasure p)
  have h_le_2929 := complex_log_estimate f (exists_normalized_moment_derivative.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast exists_normalized_moment_derivative
  rw [Real.log_mul two_ne_zero first_period_eq.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at h_le_2929
  rw [h_le_6487] at hH
  have h_loc_23854 := height_bound_of_linear_inequality (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast exists_normalized_moment_derivative) (by exact_mod_cast hdn) (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
    (dedekind_local_bound_condition_holds _ x) (Real.log_nonneg hM1) h_loc_25219
    (le_of_eq (by rw [blo_104]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_loc_21568 : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine h_loc_23854.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log first_period_eq).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 h_loc_21568
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast h_loc_18399

end Corollaries_1.NumberFieldPolynomials_4
