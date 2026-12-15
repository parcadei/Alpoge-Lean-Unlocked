module

public import P.DualNumberValuationCondition_M86713

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2

open IsLocalRing

private theorem exists_unit_zpow_eq {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩

@[instance_reducible]
private noncomputable def divisible_units_of_alg_closed (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := exists_unit_zpow_eq (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev valuation_integer_type : Type := AlgebraicClosure (ResidueField O)

private def valuation_ring_map : O →+* valuation_integer_type O :=
  (algebraMap (ResidueField O) (valuation_integer_type O)).comp (residue O)

private def units_embedding : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem map_valuation_unit :
    ∃ s : Ωˣ →* (valuation_integer_type O)ˣ, ∀ x : Oˣ,
      s (units_embedding O x) = Units.map (valuation_ring_map O).toMonoidHom x := by
  have := divisible_units_of_alg_closed (valuation_integer_type O)
  have hinj : Function.Injective (MonoidHom.toAdditive (units_embedding O)) := by
    intro x y h
    have h' : (((units_embedding O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((units_embedding O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have h_loc_7206 := Module.Baer.of_divisible (Additive (valuation_integer_type O)ˣ)
  obtain ⟨s, hs⟩ := h_loc_7206.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (valuation_ring_map O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev valuation_carrier : Type := MonoidAlgebra (valuation_integer_type O) O.ValueGroupˣ

private def valuation_units_hom : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def residue_unit_lift (s : Ωˣ →* (valuation_integer_type O)ˣ) : Ωˣ →* valuation_carrier O where
  toFun x := MonoidAlgebra.single (valuation_units_hom O x) (s x : valuation_integer_type O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def extend_unit_hom_by_zero (s : Ωˣ →* (valuation_integer_type O)ˣ) : Ω →*₀ valuation_carrier O where
  toFun y := if h : y = 0 then 0 else residue_unit_lift O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem valuation_section_apply_ne_zero (s : Ωˣ →* (valuation_integer_type O)ˣ) {u : Ω} (hu : u ≠ 0) :
    extend_unit_hom_by_zero O s u = residue_unit_lift O s (Units.mk0 u hu) := by
  simp [extend_unit_hom_by_zero, hu]

private theorem exists_unit_of_valuation_eq_one_1 {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, units_embedding O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem residue_unit_eq_one_iff (x : Oˣ) :
    valuation_ring_map O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : valuation_ring_map O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [valuation_ring_map, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (valuation_integer_type O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem unit_image_eq_one_iff (s : Ωˣ →* (valuation_integer_type O)ˣ)
    (hs : ∀ x : Oˣ, s (units_embedding O x) = Units.map (valuation_ring_map O).toMonoidHom x)
    (u : Ωˣ) : residue_unit_lift O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have com_102 : valuation_units_hom O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨wed_100, finite_family_of_valuation_bound⟩
    obtain ⟨x, rfl⟩ := exists_unit_of_valuation_eq_one_1 O (com_102.mp wed_100)
    rw [hs, Units.coe_map] at finite_family_of_valuation_bound
    exact (residue_unit_eq_one_iff O x).mp finite_family_of_valuation_bound
  · intro h
    have wed_100 : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨com_102.mpr wed_100, ?_⟩
    obtain ⟨x, rfl⟩ := exists_unit_of_valuation_eq_one_1 O wed_100
    rw [hs, Units.coe_map]
    exact (residue_unit_eq_one_iff O x).mpr h

theorem finite_field_statement_holds : joint_modular_model_polynomial_relation := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := map_valuation_unit O
  refine ⟨valuation_carrier O, inferInstance, inferInstance,
    (algebraMap (valuation_integer_type O) (valuation_carrier O)).comp (valuation_ring_map O),
    extend_unit_hom_by_zero O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, valuation_ring_map]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (valuation_integer_type O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, extend_unit_hom_by_zero O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [extend_unit_hom_by_zero]
      · rw [valuation_section_apply_ne_zero O s hu]
        exact unit_image_eq_one_iff O s hs (Units.mk0 u hu)
    have eva_108 : extend_unit_hom_by_zero O s y' ≠ 0 := by
      rw [valuation_section_apply_ne_zero O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : extend_unit_hom_by_zero O s y = extend_unit_hom_by_zero O s (y / y') * extend_unit_hom_by_zero O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ eva_108 (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end w_arith.V.number_field_polynomial_2
