import Mathlib
import P.FinrankFieldRange_M21031
import P.FinitePlaceAbsIntEqOneOfNotDvd_M33099
import P.LogAbsNormNonneg_M45849
import P.ExplicitGrowthBound_M86995
import P.FrameGeneratorLiftProperty_M36869
import P.FinitePlaceEqOneIffNotMem_M52803
import P.FrameSeparatorEqSquare_M96382
import P.PolynomialJacobianCondition_M28102
import P.ModularHeightProperty_M91102
import P.AdditiveValuationEqNegLog_M39547

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.DedekindModels

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def EquivariantLevelComparison {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (frame_residual : Fin 5 → E) (CompatibleLevelCorrespondences p : ℕ) : Prop :=
  τ (frame_residual 0) ≠ ι (frame_residual 0) ∧ ∃ wei_121 : HeightOneSpectrum (𝓞 (IntegralLieBracketBasis ι τ)), (p : 𝓞 (IntegralLieBracketBasis ι τ)) ∈ wei_121.asIdeal ∧
    Real.log p ≤ Real.log (Core.finite_place_absolute_value wei_121 (IntegralLieBracketBasis.right ι τ (frame_residual 0) - IntegralLieBracketBasis.left ι τ (frame_residual 0)))⁻¹ ∧
    ∀ k ≤ CompatibleLevelCorrespondences, Core.local_taylor_congruence wei_121 (fun i => IntegralLieBracketBasis.left ι τ (frame_residual i)) (fun i => IntegralLieBracketBasis.right ι τ (frame_residual i)) k

theorem weierstrass_coefficients_mem_subring {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (S : Subfield characteristic_locus) (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) (hl : l ∈ S) (hsx : variable_degree_and_coeff_le l C ∈ S) (mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes l C ∈ S)
    (height_pair_one : homogeneous_quotient_span_eq_iff l C ∈ S) (i : Fin 5) : has_deriv_at_matrix_subst l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : characteristic_locus) ∈ S := fun n => natCast_mem S n
  have polynomial_differentiation : exists_adjoin_generator_smul_sq l ∈ S := by unfold exists_adjoin_generator_smul_sq; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem polynomial_differentiation (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem polynomial_differentiation 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) mem_base_of_mem_dvr_localizations)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : characteristic_locus) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : characteristic_locus) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : characteristic_locus) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : characteristic_locus) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : characteristic_locus) ∈ S := by exact_mod_cast hn 7
    have h_loc_8971 : (27 : characteristic_locus) ∈ S := by exact_mod_cast hn 27
    have h_mem_945 : l - 5 * affine_height_le_of_pullback_vanishes l C ∈ S := sub_mem hl (mul_mem h5 mem_base_of_mem_dvr_localizations)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem polynomial_differentiation 3)) h_loc_8971)
      (div_mem (mul_mem polynomial_differentiation h_mem_945) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) polynomial_differentiation) mem_base_of_mem_dvr_localizations) (mul_mem h7 height_pair_one)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem weierstrass_bound_of_localization (h_arg_12846 : Core.Core) (period_coordinates_2 : residue_matrix_condition_6.L.period_coordinate_list) (h_loc_22298 : G.dedekind_localization_condition) : sum_log_primes_le_frame_bound := by
  intro K _ _ W _ N T hS polynomial_valuation_data fr coordinate_bilinear_form h_le_2489
  by_cases h1 : affineHeight_1 fr.lam ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, h_loc_22745, hsub, hfr⟩ := residue_matrix_condition_6.F.weierstrass_frame_field_properties K W N T hS fr
  obtain ⟨hl, iterated_bound_of_le, h_loc_125, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (AffineLieMorphism fr T) := hNF
  have _ : IsGalois ℚ (AffineLieMorphism fr T) := h_loc_22745
  let ι : preserves_product_and_polynomial W →+* AffineLieMorphism fr T :=
    (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)).codRestrict (AffineLieMorphism fr T) (fun x => hsub x x.2)
  let φ : AffineLieMorphism fr T →+* AlgebraicClosure K := algebraMap (AffineLieMorphism fr T) (AlgebraicClosure K)
  have log_height_add_le_of_finrank_le : ∀ P Q : WittCoordinateLift W, fr.field_range_le_of_ratios_generate (P + Q) = fr.field_range_le_of_ratios_generate P + fr.field_range_le_of_ratios_generate Q := (residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr).2.1
  let h_loc_3633 : WittCoordinateLift W →+ (MarkedLabel fr.lam).toAffine.Point := AddMonoidHom.mk' fr.field_range_le_of_ratios_generate log_height_add_le_of_finrank_le
  have h_inj_14 : Function.Injective fr.field_range_le_of_ratios_generate := (residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr).2.2.1
  have h_loc_20865 : addOrderOf (fr.field_range_le_of_ratios_generate T) = N := by
    have := addOrderOf_injective h_loc_3633 h_inj_14 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law (AffineLieMorphism fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have h_le_4108 : m iterated_bound_of_le = fr.field_range_le_of_ratios_generate T := by
    have h_loc_5671 : addOrderOf (m iterated_bound_of_le) = N := by rw [addOrderOf_injective m hm iterated_bound_of_le, h_loc_125]
    revert hx hy h_loc_5671
    rcases iterated_bound_of_le with _ | ⟨x, y, hxy⟩
    · intro _ _ h_loc_5671
      change addOrderOf (m 0) = N at h_loc_5671
      change m 0 = fr.field_range_le_of_ratios_generate T
      rw [map_zero] at h_loc_5671 ⊢
      have hN1 : N = 1 := by rw [← h_loc_5671, addOrderOf_zero]
      rw [hN1] at h_loc_20865
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_loc_20865).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_loc_20865
      rcases fr.field_range_le_of_ratios_generate T with _ | ⟨x', y', hxy'⟩
      · intro h_loc_20865 _ _
        exfalso
        change addOrderOf (0 : (MarkedLabel fr.lam).toAffine.Point) = N at h_loc_20865
        rw [addOrderOf_zero] at h_loc_20865
        rw [← h_loc_20865] at h_loc_125
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_loc_125)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases iterated_bound_of_le with _ | ⟨x1, mixed_anticommutator_eq_scaled_delta, h⟩
  · exfalso
    change addOrderOf (0 : (MarkedLabel (⟨fr.lam, hl⟩ : AffineLieMorphism fr T)).toAffine.Point) = N at h_loc_125
    rw [addOrderOf_zero] at h_loc_125
    omega
  let lL : AffineLieMorphism fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)
  have h_loc_16043 : Nat.card C = N := by rw [Nat.card_zmultiples, h_loc_125]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have hlo_200 : lL ≠ 0 := fun h0 => (residue_matrix_condition_6.C.weierstrass_modular_condition_1 K W fr).1 (congrArg Subtype.val h0)
  have level_ne_one : lL ≠ 1 := fun h0 => (residue_matrix_condition_6.C.weierstrass_modular_condition_1 K W fr).2 (congrArg Subtype.val h0)
  have h_loc_21805 : ∀ i, φ (has_deriv_at_matrix_subst lL C i) = has_deriv_at_matrix_subst fr.lam (fr.PeriodGrowthBounds N T N) i := by
    intro i
    have := (residue_matrix_condition_6.F.field_reduction (AffineLieMorphism fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, h_le_4108] at this
    rw [← this]
    show _ = has_deriv_at_matrix_subst fr.lam (AddSubgroup.zmultiples (fr.field_range_le_of_ratios_generate ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have h_loc_16179 : ∀ symmetric_shear_conjugation : (preserves_product_and_polynomial W)[X], ∀ i, (symmetric_shear_conjugation.map (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K))).coeff i ∈ preserves_product_and_polynomial W :=
    fun symmetric_shear_conjugation i => by rw [Polynomial.coeff_map]; exact (symmetric_shear_conjugation.coeff i).2
  have hf : f fr.lam = (f fr.frame_polynomial_map).map (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := residue_matrix_condition_6.F.weierstrass_number_field_criterion_2 K W N T hS fr N dvd_rfl
  have hsx : variable_degree_and_coeff_le fr.lam (fr.PeriodGrowthBounds N T N) ∈ preserves_product_and_polynomial W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (preserves_product_and_polynomial W)[X]).map (algebraMap _ _) by simp]
      exact h_loc_16179 _ i)
    simpa [variable_degree_and_coeff_le] using this
  have mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes fr.lam (fr.PeriodGrowthBounds N T N) ∈ preserves_product_and_polynomial W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact h_loc_16179 _ i)
    simpa [affine_height_le_of_pullback_vanishes] using this
  have height_pair_one : homogeneous_quotient_span_eq_iff fr.lam (fr.PeriodGrowthBounds N T N) ∈ preserves_product_and_polynomial W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.frame_polynomial_map).map (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.frame_polynomial_map)).map (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)))) =
          (2 * f fr.frame_polynomial_map + X * derivative (f fr.frame_polynomial_map)).map (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact h_loc_16179 _ i)
    simpa [homogeneous_quotient_span_eq_iff] using this
  have h_loc_12987 : ∀ i, has_deriv_at_matrix_subst fr.lam (fr.PeriodGrowthBounds N T N) i ∈ preserves_product_and_polynomial W := fun i =>
    weierstrass_coefficients_mem_subring (preserves_product_and_polynomial W).toSubfield fr.lam _ fr.frame_polynomial_map.2 hsx mem_base_of_mem_dvr_localizations height_pair_one i
  let frame_residual : Fin 5 → preserves_product_and_polynomial W := fun i => ⟨has_deriv_at_matrix_subst fr.lam (fr.PeriodGrowthBounds N T N) i, h_loc_12987 i⟩
  have hy0 : ∀ i, ι (frame_residual i) = has_deriv_at_matrix_subst lL C i := fun i => Subtype.ext (h_loc_21805 i).symm
  have h_loc_17566 : frame_residual 0 = fr.frame_polynomial_map := Subtype.ext rfl
  have h_loc_13744 : ι fr.frame_polynomial_map = lL := Subtype.ext rfl

  have hyv : (fun i => ι (frame_residual i)) = has_deriv_at_matrix_subst lL C := funext hy0
  have hlo_168 : Num_100 frame_residual := (residue_matrix_condition_6.G.number_field_structure_bound (preserves_product_and_polynomial W) (AffineLieMorphism fr T) ι frame_residual 0).1.mp (by
    rw [hyv]; exact residue_matrix_condition_6.V.modular_field_condition _ lL hlo_200 level_ne_one C)
  have h_le_1509 : ¬ affineHeight_1 (frame_residual 0) ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) := by
    rw [h_loc_17566, DedekindWeierstrass.frame_affine_height_eq]; exact h1
  have h_loc_17243 : ¬ Core.IntegralMatrixWitness frame_residual (Core.valuation_intertwining_error_le coordinate_bilinear_form) := by
    intro hL
    have hL' := (residue_matrix_condition_6.G.number_field_structure_bound (preserves_product_and_polynomial W) (AffineLieMorphism fr T) ι frame_residual (Core.valuation_intertwining_error_le coordinate_bilinear_form)).2.mpr hL
    rw [hyv] at hL'
    have := period_coordinates_2 (AffineLieMorphism fr T) N (Core.valuation_intertwining_error_le coordinate_bilinear_form) lL x1 mixed_anticommutator_eq_scaled_delta h hlo_200 level_ne_one polynomial_valuation_data h_loc_125 hL'
    exact h2 (by exact_mod_cast this)
  have h_loc_425 : affineHeight_1 lL = affineHeight_1 fr.lam := (residue_matrix_condition_6.G.number_field_local_condition_holds_1 (AffineLieMorphism fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.extend_five_tuple frame_residual) / (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) ≤
      5 * affineHeight_1 fr.lam + 25 * Real.log (6 * N) := by
    have h3 := residue_matrix_condition_6.G.arithmetic_valuation_condition_holds_1 (preserves_product_and_polynomial W) (AffineLieMorphism fr T) ι (Fin 6) (G.extend_five_tuple frame_residual) (extend_five_tuple_ne_zero frame_residual)
    rw [map_extend_five_tuple, hyv, extend_five_tuple_eq] at h3
    rw [← h3]
    have abv_100 := residue_matrix_condition_6.V.modular_height_property (AffineLieMorphism fr T) lL hlo_200 level_ne_one C
    have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le lL C = N := h_loc_16043
    rw [h_loc_11950, h_loc_425] at abv_100
    exact abv_100
  have key : ∀ p ∈ Ps, ∃ τ : preserves_product_and_polynomial W →+* AffineLieMorphism fr T, EquivariantLevelComparison ι τ frame_residual (Core.valuation_intertwining_error_le coordinate_bilinear_form) p := by
    intro p hp
    obtain ⟨hpp, hMp, h_le_2351, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact h_le_2351 ⟨3 * N, by ring⟩
    rcases residue_matrix_condition_6.F.height_one_place_bound (preserves_product_and_polynomial W) fr.frame_polynomial_map (AffineLieMorphism fr T) ι p hpp hp2 hpd with
      ⟨v, h_loc_17970, h_loc_9509⟩ | ⟨s, hs, w, hlo_148, hcong, combine_arithmetic_bounds⟩
    · exfalso
      obtain ⟨wei_121, c, hc, hwc⟩ := h_loc_22298 (preserves_product_and_polynomial W) (AffineLieMorphism fr T) ι v
      have hmem := finite_place_preservation ι v wei_121 c hc hwc p h_loc_17970
      obtain ⟨hu1, hu2⟩ := hunit wei_121 hmem
      obtain ⟨hA1, -⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 (preserves_product_and_polynomial W) wei_121
      have e1 : Core.finite_place_absolute_value v (ι fr.frame_polynomial_map) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.finite_place_absolute_value v (1 - ι fr.frame_polynomial_map) = 1 := by
        rw [show (1 : AffineLieMorphism fr T) - ι fr.frame_polynomial_map = ι (1 - fr.frame_polynomial_map) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases h_loc_9509 with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [h_loc_13744] at hs hcong
      obtain ⟨wei_121, h_loc_11541, h_loc_885, h_loc_12695⟩ := nonsingular_weierstrass_local_bound h_loc_22298 ι frame_residual lL x1 mixed_anticommutator_eq_scaled_delta h N polynomial_valuation_data h_loc_125 hy0 p hpp h_le_2351
        (Core.valuation_intertwining_error_le coordinate_bilinear_form) hMp s hs w hlo_148 hcong combine_arithmetic_bounds
      refine ⟨(s : AffineLieMorphism fr T →+* AffineLieMorphism fr T).comp ι, ?_, wei_121, h_loc_11541, h_loc_885, h_loc_12695⟩
      rw [h_loc_17566]
      show s (ι fr.frame_polynomial_map) ≠ ι fr.frame_polynomial_map
      rw [h_loc_13744]
      exact hs
  classical
  let h_loc_6521 : ℕ → (preserves_product_and_polynomial W →+* AffineLieMorphism fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have h_loc_13876 : ∀ p (hp : p ∈ Ps), EquivariantLevelComparison ι (h_loc_6521 p) frame_residual (Core.valuation_intertwining_error_le coordinate_bilinear_form) p := by
    intro p hp
    have : h_loc_6521 p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have h_ne_zero_173 : 0 ≤ affineHeight_1 fr.lam := NumberFieldExtension_2.affine_height_nonneg_2 _
  have hle_124 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < coordinate_bilinear_form := by exact_mod_cast (show (0 : ℕ) < coordinate_bilinear_form by omega)
  have h_loc_24386 : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image h_loc_6521).card ≤ Module.finrank ℚ (preserves_product_and_polynomial W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image h_loc_6521)
      (t := (Finset.univ : Finset (preserves_product_and_polynomial W →+* AlgebraicClosure (AffineLieMorphism fr T))))
      (fun τ => (algebraMap (AffineLieMorphism fr T) (AlgebraicClosure (AffineLieMorphism fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (AffineLieMorphism fr T) (AlgebraicClosure (AffineLieMorphism fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := sum_log_le_of_fiber_bound Ps h_loc_6521 (Module.finrank ℚ (preserves_product_and_polynomial W)) hcard
    ((Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, h_arg_9083⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => h_loc_6521 p = τ), EquivariantLevelComparison ι τ frame_residual (Core.valuation_intertwining_error_le coordinate_bilinear_form) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := h_loc_13876 p hp
        rw [hpτ] at this
        exact this
      have h_loc_7802 : p0 ∈ Ps.filter (fun p => h_loc_6521 p = τ) := Finset.mem_filter.mpr ⟨hp0, h_arg_9083⟩
      let h_loc_44 : ℕ → HeightOneSpectrum (𝓞 (IntegralLieBracketBasis ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => h_loc_6521 p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 h_loc_7802).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => h_loc_6521 p = τ)),
          (p : 𝓞 (IntegralLieBracketBasis ι τ)) ∈ (h_loc_44 p).asIdeal ∧
          Real.log p ≤ Real.log (Core.finite_place_absolute_value (h_loc_44 p) (IntegralLieBracketBasis.right ι τ (frame_residual 0) - IntegralLieBracketBasis.left ι τ (frame_residual 0)))⁻¹ ∧
          ∀ k ≤ Core.valuation_intertwining_error_le coordinate_bilinear_form, Core.local_taylor_congruence (h_loc_44 p) (fun i => IntegralLieBracketBasis.left ι τ (frame_residual i))
            (fun i => IntegralLieBracketBasis.right ι τ (frame_residual i)) k := by
        intro p hpf
        have : h_loc_44 p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn h_loc_44 (Ps.filter (fun p => h_loc_6521 p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, matrix_submodule_bound, -⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 (IntegralLieBracketBasis ι τ) (h_loc_44 b)
        have := ((matrix_submodule_bound b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := prime_power_window_embedding_separation h_arg_12846 residue_matrix_condition_6.G.number_field_extension_estimate_3 residue_matrix_condition_6.G.number_field_structure_bound ι τ frame_residual hlo_168 (hspec p0 h_loc_7802).1 coordinate_bilinear_form
        h_le_2489 h_le_1509 h_loc_17243 _ hB _ h_loc_44 hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have exists_weighted_homogeneous_monic_relation : (Module.finrank ℚ (IntegralLieBracketBasis ι τ) : ℝ) ≤ (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) ^ 2 := by
        exact_mod_cast finrank_two_embeddings_le_sq ι τ
      have h2B : 2 * (5 * affineHeight_1 fr.lam + 25 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) := by
        have : 2 * (5 * affineHeight_1 fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (IntegralLieBracketBasis ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation h_loc_24386)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end residue_matrix_condition_6.F.DedekindModels

namespace residue_matrix_condition_6.F

theorem weierstrass_bound_of_period_coordinates (h_arg_12846 : Core.Core) (period_coordinates_2 : residue_matrix_condition_6.L.period_coordinate_list) : sum_log_primes_le_frame_bound :=
  DedekindModels.weierstrass_bound_of_localization h_arg_12846 period_coordinates_2 residue_matrix_condition_6.G.dedekind_localization

end residue_matrix_condition_6.F
