import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private lemma quadratic_value_smul_eq_sq_mul {m : ℕ} (t : ℂ) (Y : Fin m → ℂ) : exists_bounded_radical_certificate (t • Y) = ‖t‖ ^ 2 * exists_bounded_radical_certificate Y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma log_distance_sum_bound {m : ℕ} (w Y : Fin m → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hw : Function.Injective w) (h : ∀ i, w i = t * Y i) (hY : 1 ≤ exists_bounded_radical_certificate Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (exists_bounded_radical_certificate w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖field_tower_derivation_property_of_uniformity Y‖ ^ 2 := by
  have h_loc_9693 : w = t • Y := funext fun i => h i
  have h_loc_16518 : exists_bounded_radical_certificate w = ‖t‖ ^ 2 * exists_bounded_radical_certificate Y := (congrArg exists_bounded_radical_certificate h_loc_9693).trans (quadratic_value_smul_eq_sq_mul t Y)
  have htp : 0 < ‖t‖ ^ 2 := by positivity
  have weight_difference_bound : ‖field_tower_derivation_property_of_uniformity Y‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖Y i - Y j‖ ^ 2 := by
    simp only [field_tower_derivation_property_of_uniformity, norm_prod, Finset.prod_pow]
  rw [weight_difference_bound, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
  have hij : w i - w j ≠ 0 := sub_ne_zero.mpr (hw.ne (Finset.ne_of_mem_erase hj).symm)
  have hd : ‖w i - w j‖ ^ 2 = ‖t‖ ^ 2 * ‖Y i - Y j‖ ^ 2 := by
    rw [h i, h j, ← mul_sub, norm_mul, mul_pow]
  have h_lt_1171 : 0 < exists_bounded_radical_certificate Y := lt_of_lt_of_le one_pos hY
  rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by rw [h_loc_16518]; positivity), hd, h_loc_16518,
    mul_div_mul_left _ _ htp.ne']
  exact div_le_self (sq_nonneg _) hY

private lemma log_distance_sum_le_norm_sq {d : ℕ} (w Y : Fin (d + 2) → ℂ) (l : Fin (d + 2))
    (hw : Function.Injective w) (h : w = w l • Y) :
    Real.exp (-∑ i, ∑ j ∈ Finset.univ.erase i, (Real.log (exists_bounded_radical_certificate w) - Real.log (‖w i - w j‖ ^ 2))) ≤
      ‖field_tower_derivation_property_of_uniformity Y‖ ^ 2 := by
  have hmul : ∀ i, w i = w l * Y i := fun i => congrFun h i
  have hl : w l ≠ 0 := by
    intro h0
    have hei_103 : w 0 = w 1 := by rw [hmul 0, hmul 1, h0, zero_mul, zero_mul]
    exact zero_ne_one (hw hei_103)
  have h_le_928 : Y l = 1 := mul_left_cancel₀ hl ((hmul l).symm.trans (mul_one _).symm)
  have hY : 1 ≤ exists_bounded_radical_certificate Y := by
    have := Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    simpa [exists_bounded_radical_certificate, h_le_928] using this
  exact log_distance_sum_bound w Y (w l) hl hw hmul hY

theorem valuation_compatibility_of_operator : derivative_extension_property := by
  intro _ comb cover integral
  unfold abs_valuation_compatibility_1 uniform_flag_lifting_condition
  intro n d N c X _ U y κ T σ a hU hy hA ε hε
  have hκ : ContinuousOn κ U.Ω := by
    have hc := (comb n d N c X U y κ T σ a hU hy hA (0, 0, 1)).2.1
    convert hc using 1
    funext x
    simp [BoundaryClosedFlags.exists_simultaneous_valuation_witness]
  have h_loc_16538 : ∀ x, 0 < exists_bounded_radical_certificate (y x) := fun x => by
    have := Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
    have h1 : ‖y x 1‖ ^ 2 = 1 := by simp [(hy.2.1 x).2.2]
    exact lt_of_lt_of_le one_pos (h1 ▸ this)
  have hθ : Continuous (exists_aeval_compatible_specialization y) := by
    have hyi : ∀ i, Continuous fun x => y x i := fun i => (continuous_apply i).comp hy.1
    have hn : Continuous fun x => exists_bounded_radical_certificate (y x) := by
      unfold exists_bounded_radical_certificate
      exact continuous_finsetSum _ fun i _ => ((hyi i).norm).pow 2
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
    refine (hn.log fun x => (h_loc_16538 x).ne').sub ((((hyi i).sub (hyi j)).norm.pow 2).log fun x => ?_)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (((hy.2.1 x).1).ne (Finset.ne_of_mem_erase hj).symm)))
  refine cover n N X U T (fun x => Real.exp (κ x - ε * exists_aeval_compatible_specialization y x)) hU hA.covers
    (hκ.sub (continuous_const.mul hθ).continuousOn).rexp fun γ => ?_
  obtain ⟨C₁, hC₁⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, h_loc_7960, h_le_854⟩ := hA.monomial γ
  have hsub : (T γ).prime_quotient_substitution_relations ⊆ ball (T γ).c (2 * (T γ).r) := fun ζ hζ => hζ.1
  have hopen : IsOpen (T γ).prime_quotient_substitution_relations :=
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  set K : ℝ := Real.exp C₁ * (C₂ ^ 2) ^ ε with hK
  have hK0 : 0 ≤ K := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, Real.exp (κ ((T γ).ι ζ) - ε * exists_aeval_compatible_specialization y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2 ≤
      K * ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖exists_mul_representative (a γ) ζ‖ ^ 2) := by
    intro ζ hζ
    obtain ⟨eva_108, hb⟩ := hC₁ ζ hζ
    obtain ⟨blo_104, h_loc_3489⟩ := div_ne_zero_iff.mp eva_108
    obtain ⟨-, -, h_loc_5178⟩ := h_le_854 ζ (hsub hζ)
    have h_exists_25 : 0 < ‖(T γ).J ((T γ).ι ζ)‖ := norm_pos_iff.mpr blo_104
    have hwn : 0 < ‖exists_mul_representative (a γ) ζ‖ := norm_pos_iff.mpr h_loc_3489
    have h_le_2034 : Real.exp (κ ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ‖ ^ 2 := by
      rw [← Real.exp_log (show 0 < ‖(T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ‖ ^ 2 by positivity), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    have h_loc_12994 : Real.exp (-exists_aeval_compatible_specialization y ((T γ).ι ζ)) ≤ ‖field_tower_derivation_property_of_uniformity (Y ζ)‖ ^ 2 :=
      log_distance_sum_le_norm_sq _ (Y ζ) l (hy.2.1 _).1 (h_loc_7960 ζ hζ)
    have h_loc_3796 : (‖field_tower_derivation_property_of_uniformity (Y ζ)‖ ^ 2) ^ ε ≤ (C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε := by
      rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow]
      exact Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h_loc_5178 2) hε.le
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (κ ((T γ).ι ζ) - ε * exists_aeval_compatible_specialization y ((T γ).ι ζ)) ≤
        Real.exp C₁ * ‖(T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ‖ ^ 2 *
          ((C₂ ^ 2) ^ ε * (‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε) := by
      rw [show κ ((T γ).ι ζ) - ε * exists_aeval_compatible_specialization y ((T γ).ι ζ) = κ ((T γ).ι ζ) + -exists_aeval_compatible_specialization y ((T γ).ι ζ) * ε by ring,
        Real.exp_add, Real.exp_mul]
      exact mul_le_mul h_le_2034 ((Real.rpow_le_rpow (Real.exp_pos _).le h_loc_12994 hε.le).trans h_loc_3796)
        (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine parabolic_lie_automorphism_exp_of_nilpotent_ad.trans_eq ?_
    rw [hK, norm_div]
    field_simp
  calc ∫⁻ ζ in (T γ).prime_quotient_substitution_relations,
        ENNReal.ofReal (Real.exp (κ ((T γ).ι ζ) - ε * exists_aeval_compatible_specialization y ((T γ).ι ζ)) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2)
      ≤ ∫⁻ ζ in (T γ).prime_quotient_substitution_relations, ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖exists_mul_representative (a γ) ζ‖ ^ 2) :=
        setLIntegral_mono' hopen.measurableSet fun ζ hζ =>
          (ENNReal.ofReal_le_ofReal (exists_ad_nilpotent_eigenvector_of_row_pairings ζ hζ)).trans_eq (ENNReal.ofReal_mul hK0)
    _ ≤ ∫⁻ ζ in ball (T γ).c (2 * (T γ).r), ENNReal.ofReal K *
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖exists_mul_representative (a γ) ζ‖ ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal K * ∫⁻ ζ in ball (T γ).c (2 * (T γ).r),
          ENNReal.ofReal ((‖∏ i, ζ i ^ a γ i‖ ^ 2) ^ ε / ‖exists_mul_representative (a γ) ζ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral n (a γ) (T γ).c (2 * (T γ).r) ε hε)

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
