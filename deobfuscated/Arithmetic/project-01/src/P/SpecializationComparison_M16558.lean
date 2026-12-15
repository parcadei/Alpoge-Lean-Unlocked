import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsIntegralAdjointSeparator_M11158
import P.ExtendFiveTupleEq_M85954
import P.CurvePointBound_M13907
import P.ExistsQuarticDuplicationMatrix_M72940
import P.LogAbsNormNonneg_M45849
import P.ProofOfWeierstrassModelCondition_M29177
import P.WeierstrassArithmeticLaw_M59705
import P.FrameSeparatorEqSquare_M96382
import P.SmoothHomogeneousPresentation_M60137
import P.WeierstrassDerivationSubstitution_M04305
import P.LogarithmicNumberFieldBound_M14747

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.DedekindWeierstrass

open NumberField IsDedekindDomain

noncomputable section

section h_arg_4048

variable {E : Type} [Field E] [NumberField E]

open Classical in
def dyadic_weighted_fiber_bound (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have h_ne_zero_371 : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log h_ne_zero_371 hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log h_ne_zero_371 hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem valuation_eq_neg_log (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    dyadic_weighted_fiber_bound w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [dyadic_weighted_fiber_bound, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem specialization_comparison (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have eva_108 : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, eva_108⟩, hlo⟩

theorem finite_order_eq_ramification_mul (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    dyadic_weighted_fiber_bound w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [valuation_eq_neg_log w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem ramification_index_pos_1 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end h_arg_4048

end

end residue_matrix_condition_6.F.DedekindWeierstrass

namespace residue_matrix_condition_6.F.DedekindWeierstrass

open residue_matrix_condition_6 residue_matrix_condition_6.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem finite_abs_eq_norm_pow_log {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.finite_place_absolute_value v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have wed_100 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ wed_100]
  have : (WithZero.unzero wed_100).toAdd = WithZero.log (v.valuation F x) := by
    revert wed_100
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem number_field_extension_of_submodule_geometry (submodule_geometry : residue_matrix_condition_6.C.curve_point_bound_3) (h_arg_1100 : residue_matrix_condition_6.C.subgroup_invariant_mem_of_coeff_mem) (h_arg_6518 : residue_matrix_condition_6.C.subgroup_invariant_valuation_formula) (h_arg_12524 : V.affine_height_recursive_weight_bound) (h_mem_97 : residue_matrix_condition_6.F.weierstrass_integral_condition_1)
    {F L h_arg_11088 : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field h_arg_11088] [CharZero h_arg_11088] [DecidableEq h_arg_11088] (φ : L →+* h_arg_11088) (ψ : F →+* h_arg_11088)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (orbit_coordinate_index : F) (h0 : orbit_coordinate_index ≠ 0) (h1 : orbit_coordinate_index ≠ 1) (lL : L) (h_loc_18130 : algebraMap F L orbit_coordinate_index = lL)
    (N : ℕ) (hN : 0 < N)
    (iterated_bound_of_le : (MarkedLabel lL).toAffine.Point) (h_mem_1944 : addOrderOf iterated_bound_of_le = N)
    (m : (MarkedLabel lL).toAffine.Point →+ (MarkedLabel (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (MarkedLabel lL).toAffine.Nonsingular x y),
        ∃ h' : (MarkedLabel (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (h_exists_127 : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (polynomial_ideal_point_set_condition (φ lL) (AddSubgroup.zmultiples ((N / n) • m iterated_bound_of_le))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (polynomial_span_condition_holds : v.valuation F (2 * (N : F)) = 1)
    (h_ne_zero_17 : v.valuation F orbit_coordinate_index < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.recursive_weight_bound (φ lL) (AddSubgroup.zmultiples ((N / α) • m iterated_bound_of_le)) ∧
      Core.finite_place_absolute_value v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      affineHeight_1 γ ≤ 2 * affineHeight_1 orbit_coordinate_index + 20 * Real.log (2 * N) := by
  have h_inj_168 : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have hlo_200 : lL ≠ 0 := by rw [← h_loc_18130]; exact (_root_.map_ne_zero _).mpr h0
  have level_ne_one : lL ≠ 1 := fun h => h1 (h_inj_168 (by rw [h_loc_18130, h, map_one]))
  set intermediate_field_matrix_condition_8 := AddSubgroup.zmultiples iterated_bound_of_le with intermediate_field_matrix_2
  have h_loc_6830 : Nat.card intermediate_field_matrix_condition_8 = N := by rw [intermediate_field_matrix_2, Nat.card_zmultiples, h_mem_1944]
  have : Finite intermediate_field_matrix_condition_8 := Nat.finite_of_card_ne_zero (by omega)
  have h_loc_18054 : valuation_pow_degree_le_of_total_degree_le lL intermediate_field_matrix_condition_8 = N := h_loc_6830
  have h_loc_18860 : intermediate_field_matrix_condition_8.map m = AddSubgroup.zmultiples (m iterated_bound_of_le) := by
    rw [intermediate_field_matrix_2, AddMonoidHom.map_zmultiples]
  have h_loc_5671 : addOrderOf (m iterated_bound_of_le) = N := by rw [addOrderOf_injective m hm iterated_bound_of_le, h_mem_1944]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have h_loc_7029 : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have h_mem_1418 : ∀ i, (polynomial_ideal_point_set_condition lL intermediate_field_matrix_condition_8).coeff i ∈ K0 := by
    intro i
    apply h_loc_7029
    obtain ⟨c, hc⟩ := h_exists_127 N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← h_loc_18860, (h_mem_97 L h_arg_11088 φ lL m hms intermediate_field_matrix_condition_8).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := specialization_comparison (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have h_lt_18 : 0 < e := ramification_index_pos_1 v w
  have h_ne_zero_12 : v.valuation F orbit_coordinate_index ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_lt_519 : WithZero.log (v.valuation F orbit_coordinate_index) < 0 := by
    have := (WithZero.log_lt_log h_ne_zero_12 one_ne_zero).mpr h_ne_zero_17
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F orbit_coordinate_index))).toNat with ho
  have h_loc_14404 : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F orbit_coordinate_index)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have h_lt_1183 : 0 < o := by omega
  have hwl : dyadic_weighted_fiber_bound w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← h_loc_18130, finite_order_eq_ramification_mul v w h0]
    congr 1
    push_cast
    rw [h_loc_14404]
  have h_loc_7281 : dyadic_weighted_fiber_bound w (2 * (valuation_pow_degree_le_of_total_degree_le lL intermediate_field_matrix_condition_8 : L)) = 0 := by
    have h2 : (2 * (valuation_pow_degree_le_of_total_degree_le lL intermediate_field_matrix_condition_8 : L)) = algebraMap F L (2 * (N : F)) := by
      rw [h_loc_18054, map_mul, map_natCast, map_ofNat]
    have h_loc_9568 : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, finite_order_eq_ramification_mul v w h_loc_9568, polynomial_span_condition_holds]
    simp
  have height_ratio_le : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, dyadic_weighted_fiber_bound w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, finite_order_eq_ramification_mul v w hf⟩
  obtain ⟨C0, h_arg_8903, he0, hineq⟩ := submodule_geometry L (dyadic_weighted_fiber_bound w) lL hlo_200 level_ne_one intermediate_field_matrix_condition_8 K0 e (e * o) h_loc_7281 hwl
    (Nat.mul_pos h_lt_18 h_lt_1183) ⟨orbit_coordinate_index, h_loc_18130⟩ h_mem_1418 height_ratio_le
  have h_le_6879 : C0 ≤ intermediate_field_matrix_condition_8 := fun T hT => ((h_arg_8903 T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective h_le_6879)
  set α := Nat.card C0 with hα
  have h_lt_1123 : 0 < α := Nat.card_pos
  have h_le_8731 : α ∣ N := h_loc_6830 ▸ AddSubgroup.card_dvd_of_le h_le_6879
  have h_le_6503 : N ≤ 4 * o * α ^ 2 := by
    rw [h_loc_18054] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this h_lt_18
  have h_loc_14131 : C0.map m = AddSubgroup.zmultiples ((N / α) • m iterated_bound_of_le) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m iterated_bound_of_le) := h_loc_18860 ▸ AddSubgroup.map_mono h_le_6879
    have := subgroup_eq_multiples_of_index (m iterated_bound_of_le) N h_loc_5671 hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have h_loc_24603 := h_mem_97 L h_arg_11088 φ lL m hms C0
  have h_mem_450 : ∀ i, (polynomial_ideal_point_set_condition lL C0).coeff i ∈ K0 := by
    intro i
    apply h_loc_7029
    obtain ⟨c, hc⟩ := h_exists_127 α h_le_8731 i
    refine ⟨c, ?_⟩
    rw [hc, ← h_loc_14131, h_loc_24603.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := h_arg_1100 L lL hlo_200 level_ne_one C0 he0 K0 ⟨orbit_coordinate_index, h_loc_18130⟩ h_mem_450
  have h_loc_5507 := h_arg_6518 L (dyadic_weighted_fiber_bound w) lL hlo_200 level_ne_one C0 (by
    intro T hT
    rcases ((h_arg_8903 T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at h_loc_5507
  have h_ne_zero_669 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at h_loc_5507
    exact WithTop.top_ne_coe (by rw [h_loc_5507]; rfl)
  rw [← hγ, finite_order_eq_ramification_mul v w h_ne_zero_669] at h_loc_5507
  have h_loc_19893 : valuation_pow_degree_le_of_total_degree_le lL C0 = α := rfl
  rw [h_loc_19893, ← WithTop.coe_nsmul, WithTop.coe_inj] at h_loc_5507
  have com_102 : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [h_loc_5507]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast h_lt_18.ne') h3
  refine ⟨α, h_le_8731, γ, h_ne_zero_669, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← h_loc_24603.2.2.2, h_loc_14131]
  · rw [finite_abs_eq_norm_pow_log v h_ne_zero_669]
    have h_loc_15339 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le h_loc_15339
    have exh_100 : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [exh_100, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast h_le_6503
      have h_le_1058 : (1 : ℝ) ≤ o := by exact_mod_cast h_lt_1183
      push_cast
      nlinarith
    linarith
  · have hh := h_arg_12524 L lL hlo_200 level_ne_one C0 he0
    have hlh : affineHeight_1 lL = affineHeight_1 orbit_coordinate_index := by rw [← h_loc_18130]; exact residue_matrix_condition_6.G.affine_height_map F L _ orbit_coordinate_index
    rw [← hγ, residue_matrix_condition_6.G.affine_height_map F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast h_lt_1123
    have h_loc_2180 : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h_le_8731
    have : Real.log (2 * (valuation_pow_degree_le_of_total_degree_le lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [h_loc_19893]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end residue_matrix_condition_6.F.DedekindWeierstrass

namespace residue_matrix_condition_6.F.DedekindWeierstrass

open residue_matrix_condition_6 residue_matrix_condition_6.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem lambda_ne_zero {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have h_le_6587 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero h_le_6587 (frame_difference_ne_zero_1 fr)

theorem lambda_ne_one {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := frame_difference_ne_zero_1 fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem valuation_eq_one_of_abs_eq_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.finite_place_absolute_value v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem valuation_lt_one_of_abs_lt_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.finite_place_absolute_value v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem weierstrass_bound_of_valuation_and_height (h_finite_79 : residue_matrix_condition_6.F.weierstrass_reduction_condition_4) (h_arg_5649 : residue_matrix_condition_6.C.weierstrass_arithmetic_condition_12) (h_arg_8895 : residue_matrix_condition_6.C.frame_map_additive_and_bijective) (h_arg_12982 : period_growth_coeff_mem)
    (submodule_geometry : residue_matrix_condition_6.C.curve_point_bound_3) (h_arg_1100 : residue_matrix_condition_6.C.subgroup_invariant_mem_of_coeff_mem) (h_arg_6518 : residue_matrix_condition_6.C.subgroup_invariant_valuation_formula) (h_arg_12524 : V.affine_height_recursive_weight_bound) (h_mem_97 : residue_matrix_condition_6.F.weierstrass_integral_condition_1)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : WittCoordinateLift W) (hS : SmoothHomogeneousPresentation W N T) (fr : Frame W) (fr' : Frame W)
    (h_loc_12983 : fr' ∈ ({fr, fr.source_frame, fr.target_frame} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W))) (h_loc_7281 : Core.finite_place_absolute_value v (2 * (N : preserves_product_and_polynomial W)) = 1)
    (homogeneous_pred : Core.finite_place_absolute_value v fr'.frame_polynomial_map < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α) ∈ preserves_product_and_polynomial W,
      V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α) ≠ 0 ∧
      Core.finite_place_absolute_value v (⟨V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α), hγ⟩ : preserves_product_and_polynomial W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        affineHeight_1 (V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α)) ≤ 2 * affineHeight_1 fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := h_finite_79 K W N T hS fr
  obtain ⟨hl, iterated_bound_of_le, h_loc_125, hx, hy⟩ := hfr fr' h_loc_12983
  let _ : NumberField (AffineLieMorphism fr T) := hNF
  let ι : preserves_product_and_polynomial W →+* AffineLieMorphism fr T :=
    (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)).codRestrict (AffineLieMorphism fr T) (fun x => hsub x x.2)
  let _ : Algebra (preserves_product_and_polynomial W) (AffineLieMorphism fr T) := ι.toAlgebra
  let φ : AffineLieMorphism fr T →+* AlgebraicClosure K := algebraMap (AffineLieMorphism fr T) (AlgebraicClosure K)
  let ψ : preserves_product_and_polynomial W →+* AlgebraicClosure K := algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (preserves_product_and_polynomial W) (AffineLieMorphism fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (AffineLieMorphism fr T) (ι x)
  have hN : 0 < N := hS.1
  have log_height_add_le_of_finrank_le : ∀ P Q : WittCoordinateLift W, fr'.field_range_le_of_ratios_generate (P + Q) = fr'.field_range_le_of_ratios_generate P + fr'.field_range_le_of_ratios_generate Q := (h_arg_8895 K W fr').2.1
  let h_loc_3633 : WittCoordinateLift W →+ (MarkedLabel fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.field_range_le_of_ratios_generate log_height_add_le_of_finrank_le
  have h_inj_14 : Function.Injective fr'.field_range_le_of_ratios_generate := (h_arg_8895 K W fr').2.2.1
  have h_loc_20865 : addOrderOf (fr'.field_range_le_of_ratios_generate T) = N := by
    have := addOrderOf_injective h_loc_3633 h_inj_14 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := h_arg_5649 (AffineLieMorphism fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have h_le_4108 : m iterated_bound_of_le = fr'.field_range_le_of_ratios_generate T := by
    have h_loc_5671 : addOrderOf (m iterated_bound_of_le) = N := by rw [addOrderOf_injective m hm iterated_bound_of_le, h_loc_125]
    revert hx hy h_loc_5671
    rcases iterated_bound_of_le with _ | ⟨x, y, hxy⟩
    · intro _ _ h_loc_5671
      change addOrderOf (m 0) = N at h_loc_5671
      change m 0 = fr'.field_range_le_of_ratios_generate T
      rw [map_zero] at h_loc_5671 ⊢
      have hN1 : N = 1 := by rw [← h_loc_5671, addOrderOf_zero]
      rw [hN1] at h_loc_20865
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_loc_20865).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_loc_20865
      rcases fr'.field_range_le_of_ratios_generate T with _ | ⟨x', y', hxy'⟩
      · intro h_loc_20865 _ _
        exfalso
        change addOrderOf (0 : (MarkedLabel fr'.lam).toAffine.Point) = N at h_loc_20865
        rw [addOrderOf_zero] at h_loc_20865
        rw [← h_loc_20865] at h_loc_125
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_loc_125)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have h_le_1542 : ∀ n, fr'.PeriodGrowthBounds N T n = AddSubgroup.zmultiples ((N / n) • m iterated_bound_of_le) := by
    intro n
    rw [h_le_4108]
    show AddSubgroup.zmultiples (fr'.field_range_le_of_ratios_generate ((N / n) • T)) = _
    rw [show fr'.field_range_le_of_ratios_generate ((N / n) • T) = h_loc_3633 ((N / n) • T) from rfl, map_nsmul]
    rfl
  have h_exists_127 : ∀ n, n ∣ N → ∀ i, ∃ c : preserves_product_and_polynomial W, ψ c =
      (polynomial_ideal_point_set_condition (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m iterated_bound_of_le))).coeff i := by
    intro n hn i
    have := h_arg_12982 K W N T hS fr' n hn i
    rw [h_le_1542 n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have h_loc_18130 : algebraMap (preserves_product_and_polynomial W) (AffineLieMorphism fr T) fr'.frame_polynomial_map = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.frame_polynomial_map ≠ 0 := fun h => lambda_ne_zero fr' (congrArg Subtype.val h)
  have h1 : fr'.frame_polynomial_map ≠ 1 := fun h => lambda_ne_one fr' (congrArg Subtype.val h)
  obtain ⟨α, h_le_8731, γ, h_ne_zero_669, h_arg_8141, habs, hh⟩ := number_field_extension_of_submodule_geometry submodule_geometry h_arg_1100 h_arg_6518 h_arg_12524 h_mem_97 φ ψ hψ
    fr'.frame_polynomial_map h0 h1 ⟨fr'.lam, hl⟩ h_loc_18130 N hN iterated_bound_of_le h_loc_125 m hm hms h_exists_127 v
    (valuation_eq_one_of_abs_eq_one v h_loc_7281) (valuation_lt_one_of_abs_lt_one v homogeneous_pred)
  have length_condition : V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α) = ψ γ := by rw [h_le_1542 α, h_arg_8141]; rfl
  have hmem : V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α) ∈ preserves_product_and_polynomial W := by rw [length_condition]; exact γ.2
  refine ⟨α, h_le_8731, hmem, ?_, ?_, ?_⟩
  · rw [length_condition]; exact (_root_.map_ne_zero ψ).mpr h_ne_zero_669
  · have : (⟨V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α), hmem⟩ : preserves_product_and_polynomial W) = γ := Subtype.ext length_condition
    rw [this]; exact habs
  · rw [length_condition, residue_matrix_condition_6.G.affine_height_map (preserves_product_and_polynomial W) (AlgebraicClosure K) ψ, ← frame_affine_height_eq]
    exact hh

end

end residue_matrix_condition_6.F.DedekindWeierstrass

namespace residue_matrix_condition_6.F

open residue_matrix_condition_6 NumberField IsDedekindDomain

theorem analytic_polynomial_of_curve_data (h_finite_79 : weierstrass_reduction_condition_4) (h_mem_97 : weierstrass_integral_condition_1) : analytic_polynomial_bound_2 := by
  intro K _ _ W _ N T hS fr fr' h_loc_12983 v h2 hl
  obtain ⟨α, h_le_8731, hγ, h_ne_zero_669, habs, hh⟩ := DedekindWeierstrass.weierstrass_bound_of_valuation_and_height h_finite_79 residue_matrix_condition_6.C.weierstrass_arithmetic_law residue_matrix_condition_6.C.weierstrass_modular_condition_2
    residue_matrix_condition_6.F.proof_of_weierstrass_model_condition residue_matrix_condition_6.C.curve_point_bound_1 residue_matrix_condition_6.C.weierstrass_valuation_condition_holds_1 residue_matrix_condition_6.C.valued_field_criterion_2 residue_matrix_condition_6.V.logarithmic_number_field_bound_1 h_mem_97
    K W N T hS fr fr' h_loc_12983 v h2 hl
  exact ⟨α, h_le_8731, h_ne_zero_669, hγ, habs, hh⟩

theorem analytic_field_extension_property_3 : analytic_polynomial_bound_1 := by
  intro h_arg_1470 _ _ _ _ _ _ _
  refine DedekindWeierstrass.exists_finite_bad_places (DedekindWeierstrass.finite_place_bound_twice_level ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, h_le_8731, h_ne_zero_669, hγ, habs, hh⟩ := h_arg_1470 K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, h_le_8731, hγ, h_ne_zero_669, habs, hh⟩

theorem dedekind_condition_of_curve_data (h_finite_79 : weierstrass_reduction_condition_4) (h_mem_97 : weierstrass_integral_condition_1) : dedekind_weierstrass_condition_1 :=
  DedekindWeierstrass.exists_finite_bad_places (DedekindWeierstrass.finite_place_bound_twice_level (fun K _ _ W _ N T hS fr v h2 hl =>
    DedekindWeierstrass.weierstrass_bound_of_valuation_and_height h_finite_79 residue_matrix_condition_6.C.weierstrass_arithmetic_law residue_matrix_condition_6.C.weierstrass_modular_condition_2 residue_matrix_condition_6.F.proof_of_weierstrass_model_condition
      residue_matrix_condition_6.C.curve_point_bound_1 residue_matrix_condition_6.C.weierstrass_valuation_condition_holds_1 residue_matrix_condition_6.C.valued_field_criterion_2 residue_matrix_condition_6.V.logarithmic_number_field_bound_1 h_mem_97
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end residue_matrix_condition_6.F
