import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace ValuationRingUnits

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F)

private theorem coe_unit_inv (u : P.Rˣ) : (((u⁻¹ : P.Rˣ) : P.R) : F) = ((u : P.R) : F)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]

private theorem place_unit_ne_zero_1 (u : P.Rˣ) : ((u : P.R) : F) ≠ 0 := by
  intro h
  have h1 : ((u : P.R) : F) * (((u⁻¹ : P.Rˣ) : P.R) : F) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private theorem valuation_index_unit_mul_pow [IsDiscreteValuationRing P.R] {ϖ : P.R} (hϖ : Irreducible ϖ)
    (u : P.Rˣ) (m : ℕ) : P.valuation_index (((u : P.R) * ϖ ^ m : P.R) : F) = m := by
  unfold Place_1.valuation_index
  have hS : {n : ℕ | ∃ h : (((u : P.R) * ϖ ^ m : P.R) : F) ∈ P.R,
      (⟨_, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.Iic m := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, Subtype.coe_eta]
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, Units.dvd_mul_left]
    constructor
    · rintro ⟨-, h⟩
      exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp h
    · intro h
      exact ⟨SetLike.coe_mem _, pow_dvd_pow ϖ h⟩
  rw [hS, csSup_Iic]

private theorem unit_mul_zpow_mem_iff {ϖ : P.R} (hϖ : Irreducible ϖ) (u : P.Rˣ) (w : ℤ) :
    ((u : P.R) : F) * (ϖ : F) ^ w ∈ P.R ↔ 0 ≤ w := by
  have h_ne_zero_1094 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  constructor
  · intro hmem
    by_contra hw
    push Not at hw
    obtain ⟨m, hm⟩ : ∃ m : ℕ, w = -(m : ℤ) := ⟨(-w).toNat, by omega⟩
    have hm0 : m ≠ 0 := by omega
    have h1 : (⟨_, hmem⟩ : P.R) * (((u⁻¹ : P.Rˣ) : P.R) * ϖ ^ m) = 1 := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one,
        coe_unit_inv, hm, zpow_neg, zpow_natCast]
      have hu := place_unit_ne_zero_1 P u
      field_simp
    have h2 : IsUnit (((u⁻¹ : P.Rˣ) : P.R) * ϖ ^ m) :=
      ⟨⟨_, _, by rw [mul_comm]; exact h1, h1⟩, rfl⟩
    rw [Units.isUnit_units_mul] at h2
    exact hϖ.not_isUnit ((isUnit_pow_iff hm0).mp h2)
  · intro hw
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw
    rw [zpow_natCast]
    exact ((u : P.R) * ϖ ^ m : P.R).2

private theorem valuation_exponent_unit_mul_uniformizer [IsDiscreteValuationRing P.R] {ϖ : P.R} (hϖ : Irreducible ϖ)
    (u : P.Rˣ) (z : ℤ) : P.valuation_pow_degree_le_of_total_degree_le (((u : P.R) : F) * (ϖ : F) ^ z) = z := by
  have h_ne_zero_1094 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  by_cases hz : 0 ≤ z
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have h : ((u : P.R) : F) * (ϖ : F) ^ (m : ℤ) = (((u : P.R) * ϖ ^ m : P.R) : F) := by
      rw [zpow_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [h, Place_1.valuation_pow_degree_le_of_total_degree_le]
    simp only [SetLike.coe_mem, ↓reduceIte]
    rw [valuation_index_unit_mul_pow P hϖ]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, z = -(m : ℤ) := ⟨(-z).toNat, by omega⟩
    have hnot : ((u : P.R) : F) * (ϖ : F) ^ z ∉ P.R := by
      rw [unit_mul_zpow_mem_iff P hϖ]
      exact hz
    have hinv : (((u : P.R) : F) * (ϖ : F) ^ z)⁻¹ = ((((u⁻¹ : P.Rˣ) : P.R) * ϖ ^ m : P.R) : F) := by
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_unit_inv, hm, mul_inv, zpow_neg,
        inv_inv, zpow_natCast]
    rw [Place_1.valuation_pow_degree_le_of_total_degree_le]
    simp only [hnot, ↓reduceIte]
    rw [hinv, valuation_index_unit_mul_pow P hϖ, hm]

private theorem exists_unit_mul_uniformizer_zpow [IsDiscreteValuationRing P.R] {ϖ : P.R} (hϖ : Irreducible ϖ)
    {a : F} (ha : a ≠ 0) : ∃ (u : P.Rˣ) (z : ℤ), a = ((u : P.R) : F) * (ϖ : F) ^ z := by
  by_cases h : a ∈ P.R
  · have h0 : (⟨a, h⟩ : P.R) ≠ 0 := fun h' => ha (congrArg Subtype.val h')
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
    refine ⟨u, n, ?_⟩
    have h1 := congrArg Subtype.val hu
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h1
    rw [zpow_natCast]
    exact h1
  · have hi : a⁻¹ ∈ P.R := (P.R.mem_or_inv_mem a).resolve_left h
    have h0 : (⟨a⁻¹, hi⟩ : P.R) ≠ 0 := fun h' => ha (inv_eq_zero.mp (congrArg Subtype.val h'))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
    refine ⟨u⁻¹, -(n : ℤ), ?_⟩
    have h1 := congrArg Subtype.val hu
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h1
    change a⁻¹ = _ at h1
    rw [coe_unit_inv, zpow_neg, zpow_natCast, ← mul_inv, ← h1, inv_inv]

end ValuationRingUnits

theorem ideal_valuation_condition_1 : valuation_restriction_condition_73 := by
  intro hX
  have hM : intermediate_field_polynomial_condition_52 := by
    intro k F _ _ _ _ P a b ha hb
    have := hX k F P
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
    have h_ne_zero_1094 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    obtain ⟨u, z, rfl⟩ := ValuationRingUnits.exists_unit_mul_uniformizer_zpow P hϖ ha
    obtain ⟨v, w, rfl⟩ := ValuationRingUnits.exists_unit_mul_uniformizer_zpow P hϖ hb
    have h : ((u : P.R) : F) * (ϖ : F) ^ z * (((v : P.R) : F) * (ϖ : F) ^ w) =
        (((u * v : P.Rˣ) : P.R) : F) * (ϖ : F) ^ (z + w) := by
      rw [Units.val_mul, MulMemClass.coe_mul, zpow_add₀ h_ne_zero_1094]
      ring
    rw [h, ValuationRingUnits.valuation_exponent_unit_mul_uniformizer P hϖ, ValuationRingUnits.valuation_exponent_unit_mul_uniformizer P hϖ,
      ValuationRingUnits.valuation_exponent_unit_mul_uniformizer P hϖ]
  have hR : intermediate_field_polynomial_principle := by
    intro k F _ _ _ _ P a
    have := hX k F P
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
    by_cases ha : a = 0
    · subst ha
      exact ⟨fun _ => P.local_contribution_bound_zero 0, fun _ => P.R.zero_mem⟩
    rw [P.filtration_iff_le_valuation ha]
    obtain ⟨u, z, rfl⟩ := ValuationRingUnits.exists_unit_mul_uniformizer_zpow P hϖ ha
    rw [ValuationRingUnits.valuation_exponent_unit_mul_uniformizer P hϖ, ValuationRingUnits.unit_mul_zpow_mem_iff P hϖ]
  have hA : place_level_closed_under_add := by
    intro k F _ _ _ _ P n a b ha hb
    have := hX k F P
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
    have h_ne_zero_1094 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    have h_loc_19816 : P.valuation_pow_degree_le_of_total_degree_le (ϖ : F) = 1 := by
      simpa using ValuationRingUnits.valuation_exponent_unit_mul_uniformizer P hϖ 1 1
    have key : ∀ x : F, P.finrank_le_sum_local_contributions n x ↔ x * (ϖ : F) ^ (-n) ∈ P.R := by
      intro x
      by_cases hx : x = 0
      · subst hx
        exact ⟨fun _ => by rw [zero_mul]; exact P.R.zero_mem, fun _ => P.local_contribution_bound_zero n⟩
      rw [hR k F P, P.filtration_iff_le_valuation hx, P.filtration_iff_le_valuation (mul_ne_zero hx (zpow_ne_zero _ h_ne_zero_1094)),
        hM k F P _ _ hx (zpow_ne_zero _ h_ne_zero_1094), P.valuation_exponent_zpow_1 hM h_ne_zero_1094, h_loc_19816]
      omega
    rw [key] at ha hb ⊢
    rw [add_mul]
    exact add_mem ha hb
  refine ⟨hM, hA, ?_, hR, ?_⟩
  · intro k F _ _ _ _ P c hc
    have hc' : algebraMap k F c ≠ 0 := (map_ne_zero _).mpr hc
    have hci : algebraMap k F c⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero hc)
    have h1 := hM k F P _ _ hc' hci
    rw [← map_mul, mul_inv_cancel₀ hc, map_one, P.neighborhood_condition_prod hM] at h1
    have h2 := (P.filtration_iff_le_valuation hc').mp ((hR k F P _).mp (P.coefficient_map_eq c))
    have h3 := (P.filtration_iff_le_valuation hci).mp ((hR k F P _).mp (P.coefficient_map_eq c⁻¹))
    omega
  · intro k F _ _ _ _ P
    have := hX k F P
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
    exact ⟨ϖ, by simpa using ValuationRingUnits.valuation_exponent_unit_mul_uniformizer P hϖ 1 1⟩

end w_arith.IntermediateFieldIndependence_2
