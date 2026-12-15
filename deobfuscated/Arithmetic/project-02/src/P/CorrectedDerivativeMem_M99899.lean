import P.ResidueBasisLifts_M35447
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldBases

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

noncomputable def relative_derivation_of_lift (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : CompatibleReductionLift d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem derivation_commutator_formula (hL : Bou_101) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : CompatibleReductionLift d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.field_algebra_condition_10 Ω F X.D (relative_derivation_of_lift X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem corrected_derivative_mem (hL : Bou_101) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : CompatibleReductionLift d a) (exists_chain_preimage : ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  unfold Frame.R at hq ⊢
  rw [hL.algebraic_extension_condition_1] at hq ⊢
  intro P
  have h_loc_17231 := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h_loc_17231 ⊢
  have hz : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := P.rec_101 hL.algebraic_extension_condition_3
  obtain ⟨hw, hK⟩ := X.canonical_order_of_uniformizer hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 hL.field_extension_condition_11 P hz
  have h_loc_19869 := derivation_commutator_formula hL X ha P.exists_bounded_homogeneous_reduction
  have h_loc_21498 : a P.exists_bounded_homogeneous_reduction ∈ P.R := (hL.field_algebra_condition_4 Ω F P _).mpr (exists_chain_preimage P)
  rw [hK] at h_loc_17231 ⊢
  set z := P.exists_bounded_homogeneous_reduction
  set w := X.D z
  have log_height_linear_family : q / w ^ 3 ∈ P.R := by
    rw [hL.field_algebra_condition_4]
    rcases h_loc_17231 with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases tan_101 : q = 0
      · left; rw [tan_101, zero_div]
      · right
        rw [P.ord_div hM tan_101 (pow_ne_zero 3 hw), P.valuation_exponent_pow hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have h_le_3097 : q = w ^ 3 * h := by rw [hh]; field_simp
  have h_le_267 := ((hL.field_finset_condition Ω F P z a d hz ha).1).mpr h_loc_21498
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have h_loc_21619 := ((hL.field_finset_condition Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have h_loc_19016 : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (h_le_267 h log_height_linear_family) (mul_mem (mul_mem ?_ log_height_linear_family) (h_loc_21619 _ h_loc_21498))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, h_loc_19869, h_le_3097, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.valuation_pow_degree_le_of_total_degree_le w) = 3 * P.valuation_pow_degree_le_of_total_degree_le w + 0 by ring]
  refine P.place_bound_const_mul hM ?_ ((hL.field_algebra_condition_4 Ω F P _).mp h_loc_19016)
  right
  rw [P.valuation_exponent_pow hM hw]
  push_cast
  rfl

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldBases
