import P.BoundedParameterIffLe_M97015
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniformInvariantPower_M20702
import P.ThetaFieldPolynomialCondition_M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv Ari_100 exists_monic_division_degree_bound)
open Top.AbsoluteValueExtension
open Top (BoundedLieFiltration)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)
theorem intermediate_field_estimate_9 : intermediate_field_polynomial_condition_37 := by
  classical
  intro _ integral_base_of_positive_level germ_polynomial_compatibility_laws sep h_arg_4930 fin good h_arg_13096 S ord D complexity_select_option
  obtain ⟨k, h_loc_8453, h_loc_11950⟩ := ord D complexity_select_option
  haveI := h_loc_8453
  obtain ⟨MonotoneOrbitBounds, h_arg_12240, h_loc_15795⟩ := exists_uniform_invariant_power k
  refine ⟨MonotoneOrbitBounds * D.n.factorial, (S.C D).ζ 3, mul_pos h_arg_12240 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf homogeneous_relation_matrix uniform_intermediate_valuation_condition_1 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨admissible_of_bounded_matrix_tests, hIn, hkx⟩ := (good D (S.C D)).2 x (analytic_matrix_of_root_coordinate D homogeneous_relation_matrix)
  haveI : FiniteDimensional ℚ admissible_of_bounded_matrix_tests := hIn.2.1
  have h_loc_1076 := (S.C D).wf _ x x u uniform_intermediate_valuation_condition_1
  rcases Nat.eq_zero_or_pos f with rfl | pair_eq_code_of_equality
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).GaloisLevelCompatibility (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x homogeneous_relation_matrix.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [arithmeticAction_1], fun N _ i j => by simp⟩
    have h_le_3028 : (S.C D).GaloisLevelCompatibility (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at uniform_intermediate_valuation_condition_1; exact uniform_intermediate_valuation_condition_1
    obtain ⟨hf1, -⟩ := fin D (S.C D) admissible_of_bounded_matrix_tests x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_le_3028
    obtain ⟨j, A, e⟩ := det_difference_equiv_zero (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show pairing_condition_of_abs_det_le (1 : transform_compatible D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, exists_mvpolynomial_of_bivariate, projections_preserve_neg_eigenspace, hPc⟩ := sep D 𝔱 x homogeneous_relation_matrix
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := h_loc_11950 𝔱 x δ₀ homogeneous_relation_matrix hsep
  obtain ⟨-, -, h_loc_12976, -⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (fixed_of_pointwise_stabilizer D homogeneous_relation_matrix.1.2.2 hsep.1.2.2)
  haveI : Finite (definable_coordinate_bounds δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : BoundedLieFiltration := k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ⊔ admissible_of_bounded_matrix_tests
  have h_loc_2999 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer InvariantTensorStabilizer ((S.C D).ζ 3)) hζ f
  have h_loc_20823 : bou_100 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : MonotoneOrbitBounds ∣ MonotoneOrbitBounds * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ MonotoneOrbitBounds * D.n.factorial).trans cf
    have h1 : bou_100 k τ := by
      show bou_100 k (v.σ ^ f); rw [hs, pow_mul]; exact (projection_sum_smul_eq_self k).pow_mem (h_loc_15795 v.σ) s
    have h2 : bou_100 (IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) τ := by
      show bou_100 _ (v.σ ^ f); rw [hs', pow_mul]; exact (projection_sum_smul_eq_self _).pow_mem (factorial_pow_fixes_spectrum δ₀ v.σ) s'
    exact bounded_parameter_iff_le.2 (sup_le (sup_le (bounded_parameter_iff_le.1 h1) (bounded_parameter_iff_le.1 h2)) (bounded_parameter_iff_le.1 (hkx τ u h_loc_2999 uniform_intermediate_valuation_condition_1)))
  let mk : InvariantTensorStabilizer → ℕ → transform_compatible D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).GaloisLevelCompatibility σ x x w then h.choose else 1
  have h_loc_20576 : ∀ σ, bou_100 k' σ → (S.C D).GaloisLevelCompatibility σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact uniform_intermediate_valuation_condition_1
    · have ex := (integral_base_of_positive_level D (S.C D) admissible_of_bounded_matrix_tests x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_loc_10163 : ∀ σ, (S.C D).GaloisLevelCompatibility σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact uniform_intermediate_valuation_condition_1
    · by_cases ex : ∃ w, (S.C D).GaloisLevelCompatibility σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have h_loc_4655 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => complex_index (Complex.I * eval b projections_preserve_neg_eigenspace)
  obtain ⟨P, hPb, hPe⟩ := h_arg_13096 D.n N δ₀ wt k' mk is_compatible_lie_extension hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀))
        (IntermediateField.subset_adjoin ℚ (definable_coordinate_bounds δ₀) hb)), h_loc_12976 b hb, abs_integral_parameter_le_one _, by
      obtain ⟨z, hz, hzb⟩ := eigenvector_of_field_action δ₀ hb
      show complex_index (Complex.I * eval b⁻¹ projections_preserve_neg_eigenspace) = -complex_index (Complex.I * eval b projections_preserve_neg_eigenspace)
      rw [inv_eq_conj_of_norm_one (h_loc_12976 b hb)]; exact (eigenvector_of_field_restriction D homogeneous_relation_matrix.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, h_arg_1799, hE⟩ := fin D (S.C D) admissible_of_bounded_matrix_tests x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (h_loc_20576 _ ((projection_sum_smul_eq_self k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (h_loc_20576 σ' hσ') (h_loc_20576 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (h_loc_20576 σ hσ)).2.2.2.1 M' M hM hd, E, h_arg_1799, fun σ hσ => ?_⟩
      rcases h_loc_10163 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : bou_100 k' w.σ := hw.exists_base_coordinates_of_galois_stable_line
      obtain ⟨ψ, hψ, h_loc_7902, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (h_loc_20576 _ hfw)
      obtain ⟨P', hP'⟩ := exists_mvpolynomial_of_bivariate ψ hψ
      obtain ⟨-, -, h_arg_13020, -⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 ψ hψ.1.1 hψ.2.1 (fixed_of_pointwise_stabilizer D homogeneous_relation_matrix.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_loc_7902 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := eigenvector_of_field_action δ₀ hb
      obtain ⟨e1, e2⟩ := aeval_eigenpair hP' hz hzb
      exact ⟨h_arg_13020 _ e2, hψs z _ _ hz (eigenvector_of_field_restriction D homogeneous_relation_matrix.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_loc_20823 (frobenius_pow_property v pair_eq_code_of_equality)
  rw [h_loc_4655] at hPe
  have hom := adjoint_congruence_family hp D.L hPe fun M M0 a => (h_loc_1076.2.2.2.2 M M0 a).1
  have det := det_aeval_ne_zero_of_spectrum δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', h_loc_457, a', ha'⟩ := exists_integral_coordinate_multiple a
    have mt : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := fixed_of_congruent_mul_vec hp hPe a' fun M i M0 => germ_polynomial_compatibility_laws D (S.C D) τ x u uniform_intermediate_valuation_condition_1 a' (ad_root_mul_vec_eq_zero D homogeneous_relation_matrix mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 h_loc_457.ne') this
  obtain ⟨iso, -⟩ := h_arg_4930 D x homogeneous_relation_matrix.1.1 _ hom det (fixed_of_pointwise_stabilizer D homogeneous_relation_matrix.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine is_integral_aeval_of_spectrum δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end finite_scale_index.has_prescribed_valuation_exponents
