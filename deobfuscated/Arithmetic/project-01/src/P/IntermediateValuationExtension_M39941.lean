module
public import P.IntermediateValuationConditionHolds_M50325
public import P.InducedFieldEqClosure_M45952

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Topology Filter IntermediateFieldValuation_1

private theorem exists_uniformizer_of_comap_dvr {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (F : IntermediateField L' K') (O : ValuationSubring K')
    (h_loc_6526 : IsDiscreteValuationRing (O.comap (algebraMap F K'))) :
    ∃ ϖ ∈ F, ϖ ≠ 0 ∧ O.valuation ϖ < 1 ∧
      ∀ y ∈ F, y ≠ 0 → ∃ n : ℤ, O.valuation y = O.valuation ϖ ^ n := by
  set R := O.comap (algebraMap F K') with hR
  have hunit : ∀ u : Rˣ, O.valuation (((u : R) : F) : K') = 1 := by
    intro u
    have h1 : O.valuation (((u : R) : F) : K') ≤ 1 := (O.valuation_le_one_iff _).2 (u : R).2
    have h2 : O.valuation ((((u⁻¹ : Rˣ) : R) : F) : K') ≤ 1 :=
      (O.valuation_le_one_iff _).2 ((u⁻¹ : Rˣ) : R).2
    have h3 : (((u : R) : F) : K') * ((((u⁻¹ : Rˣ) : R) : F) : K') = 1 := by
      change ((((u * u⁻¹ : Rˣ) : R) : F) : K') = 1
      rw [mul_inv_cancel]
      rfl
    have h4 := congrArg O.valuation h3
    rw [map_mul, map_one] at h4
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = _ := h4.symm
      _ ≤ O.valuation (((u : R) : F) : K') * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨h_ne_zero_341, h_ne_zero_1094⟩ := IsDiscreteValuationRing.exists_irreducible R
  have log_height_nat_cast_le_finrank_mul : ∀ x : R, x ≠ 0 →
      ∃ n : ℕ, O.valuation ((x : F) : K') = O.valuation (((h_ne_zero_341 : R) : F) : K') ^ n := by
    intro x hx
    obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx h_ne_zero_1094
    refine ⟨n, ?_⟩
    have : ((x : F) : K') = (((u : R) : F) : K') * (((h_ne_zero_341 : R) : F) : K') ^ n := by
      rw [hxu]; simp
    rw [this, map_mul, map_pow, hunit, one_mul]
  refine ⟨((h_ne_zero_341 : R) : F), ((h_ne_zero_341 : R) : F).2, ?_, ?_, ?_⟩
  · intro h
    exact h_ne_zero_1094.ne_zero (Subtype.ext (Subtype.ext (by simpa using h)))
  · have h1 : O.valuation (((h_ne_zero_341 : R) : F) : K') ≤ 1 := (O.valuation_le_one_iff _).2 (h_ne_zero_341 : R).2
    refine lt_of_le_of_ne h1 fun h => h_ne_zero_1094.not_isUnit ?_
    have eva_108 : ((h_ne_zero_341 : R) : F) ≠ 0 := fun h0 => h_ne_zero_1094.ne_zero (Subtype.ext h0)
    have hinv : (((h_ne_zero_341 : R) : F)⁻¹ : F) ∈ R := by
      change ((((h_ne_zero_341 : R) : F)⁻¹ : F) : K') ∈ O
      rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ eva_108)⟩
  · intro y hy hy0
    rcases R.mem_or_inv_mem ⟨y, hy⟩ with h | h
    · have eva_108 : (⟨⟨y, hy⟩, h⟩ : R) ≠ 0 := fun h0 =>
        hy0 (congrArg (fun r : R => ((r : F) : K')) h0)
      obtain ⟨n, hn⟩ := log_height_nat_cast_le_finrank_mul _ eva_108
      exact ⟨n, by rw [zpow_natCast]; exact hn⟩
    · have eva_108 : (⟨(⟨y, hy⟩ : F)⁻¹, h⟩ : R) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun r : R => ((r : F) : K')) h0
        simp only [IntermediateField.coe_inv, ZeroMemClass.coe_zero, inv_eq_zero] at h1
        exact hy0 h1
      obtain ⟨n, hn⟩ := log_height_nat_cast_le_finrank_mul _ eva_108
      refine ⟨-(n : ℤ), ?_⟩
      have : O.valuation y⁻¹ = O.valuation (((h_ne_zero_341 : R) : F) : K') ^ n := by simpa using hn
      rw [zpow_neg, zpow_natCast, ← this, map_inv₀, inv_inv]

private theorem valuation_bound_of_finite_extension {L' K' Γ : Type} [Field L'] [Field K']
    [Algebra L' K'] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K' Γ)
    (F : IntermediateField L' K') [FiniteDimensional F K'] {ϖ : K'} (h_ne_zero_1094 : ϖ ≠ 0)
    (h_loc_19816 : v ϖ < 1) (com_102 : ∀ y ∈ F, y ≠ 0 → ∃ n : ℤ, v y = v ϖ ^ n) (z : K')
    (hz : z ≠ 0) :
    ∃ n : ℕ, v ϖ ^ n < v z := by
  by_contra hcon
  push Not at hcon
  have h_lt_46 : 0 < v ϖ := v.pos_iff.2 h_ne_zero_1094
  have hzpos : 0 < v z := v.pos_iff.2 hz
  have coordinate_height_bound_one : v z ≤ 1 := (hcon 1).trans (by simpa using h_loc_19816.le)
  have hlo_102 : ∀ c ∈ F, c ≠ 0 → v z < v c := by
    intro c hc hc0
    obtain ⟨k, hk⟩ := com_102 c hc hc0
    rw [hk]
    calc v z ≤ v ϖ ^ (k.toNat + 1) := hcon _
      _ = v ϖ ^ ((k.toNat + 1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ < v ϖ ^ k := zpow_lt_zpow_right_of_lt_one₀ h_lt_46 h_loc_19816 (by omega)
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hp0 : minpoly F z ≠ 0 := minpoly.ne_zero hint
  have scaled_root_bound : Polynomial.aeval z (minpoly F z) = 0 := minpoly.aeval F z
  rw [Polynomial.aeval_eq_sum_range] at scaled_root_bound
  set p := minpoly F z with hp
  set i0 := p.natTrailingDegree with h_arg_5336
  have mul_vec_mem_kernel : i0 ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree p))
  have hc0 : p.coeff i0 ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp0
  rw [← Finset.add_sum_erase _ _ mul_vec_mem_kernel] at scaled_root_bound
  have ht : v (p.coeff i0 • z ^ i0) ≠ 0 := by
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ hzpos.ne')
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hc0
  have hlt : v (∑ i ∈ (Finset.range (p.natDegree + 1)).erase i0, p.coeff i • z ^ i) <
      v (p.coeff i0 • z ^ i0) := by
    refine v.map_sum_lt ht fun i hi => ?_
    obtain ⟨eva_108, -⟩ := Finset.mem_erase.1 hi
    by_cases hci : p.coeff i = 0
    · rw [hci, zero_smul, map_zero]
      exact zero_lt_iff.2 ht
    have hgt : i0 < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hci) (Ne.symm eva_108)
    obtain ⟨m, rfl⟩ : ∃ m, i = i0 + m + 1 := ⟨i - i0 - 1, by omega⟩
    have hba : v z * v (algebraMap F K' (p.coeff (i0 + m + 1))) <
        v (algebraMap F K' (p.coeff i0)) := by
      have hq := hlo_102 ((algebraMap F K' (p.coeff i0)) / (algebraMap F K' (p.coeff (i0 + m + 1))))
        (by simp only [← map_div₀]; exact (p.coeff i0 / p.coeff (i0 + m + 1)).2)
        (div_ne_zero ((map_ne_zero _).2 hc0) ((map_ne_zero _).2 hci))
      rw [map_div₀] at hq
      have h_lt_942 : 0 < v (algebraMap F K' (p.coeff (i0 + m + 1))) :=
        v.pos_iff.2 ((map_ne_zero _).2 hci)
      exact (lt_div_iff₀ h_lt_942).1 hq
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    have h_le_1494 : v z ^ m ≤ 1 := pow_le_one₀ zero_le coordinate_height_bound_one
    calc v (algebraMap F K' (p.coeff (i0 + m + 1))) * v z ^ (i0 + m + 1)
        = (v z * v (algebraMap F K' (p.coeff (i0 + m + 1)))) * v z ^ m * v z ^ i0 := by
          rw [pow_succ, pow_add]; ac_rfl
      _ ≤ (v z * v (algebraMap F K' (p.coeff (i0 + m + 1)))) * 1 * v z ^ i0 := by gcongr
      _ < v (algebraMap F K' (p.coeff i0)) * v z ^ i0 := by
        rw [mul_one]
        exact mul_lt_mul_of_pos_right hba (pow_pos hzpos _)
  have := congrArg v scaled_root_bound
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_zero] at this
  exact ht this

theorem intermediate_valuation_extension : henselian_dvr_with_integral_log_deriv := by
  classical
  intro L' K' _ _ _ _ F O h_loc_6526 hfin D hDF exh_100
  let v := O.valuation
  let M := UniformSpace.Completion (WithVal v)
  let ι : K' →+* M := UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v).symm.toRingHom
  let is_algebraic_of_integral_generators : Algebra K' M := ι.toAlgebra
  let subring_algebra : Algebra L' M := (ι.comp (algebraMap L' K')).toAlgebra
  have tower_1 : @IsScalarTower L' K' M _ is_algebraic_of_integral_generators.toSMul subring_algebra.toSMul :=
    @IsScalarTower.of_algebraMap_eq L' K' M _ _ _ _ is_algebraic_of_integral_generators subring_algebra fun _ => rfl
  let _ := subring_algebra
  have h_loc_12280 : ∀ x : K', Valued.v (ι x) = v x := fun x => Valued.valuedCompletion_apply _
  obtain ⟨ϖ, h_mem_2218, h_ne_zero_1094, h_loc_19816, h_loc_17555⟩ := exists_uniformizer_of_comap_dvr F O h_loc_6526
  have h_loc_4799 := valuation_bound_of_finite_extension v F h_ne_zero_1094 h_loc_19816 h_loc_17555
  let A : IntermediateField L' M := F.map (@IsScalarTower.toAlgHom L' K' M _ _ _ _ is_algebraic_of_integral_generators subring_algebra tower_1)
  have h_iff_13 : ∀ a, a ∈ A ↔ ∃ y ∈ F, ι y = a := fun a => IntermediateField.mem_map F
  have h_mem_2018 : ι ϖ ∈ A := (h_iff_13 _).2 ⟨ϖ, h_mem_2218, rfl⟩
  have uniformizer_ne_zero_1 : ι ϖ ≠ 0 := (map_ne_zero ι).2 h_ne_zero_1094
  have h_loc_6046 : Valued.v (ι ϖ) < 1 := by rw [h_loc_12280]; exact h_loc_19816
  have h_exists_177 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v (ι ϖ) ^ n := by
    intro a ha ha0
    obtain ⟨y, hy, rfl⟩ := (h_iff_13 a).1 ha
    have hy0 : y ≠ 0 := by rintro rfl; exact ha0 (map_zero ι)
    obtain ⟨n, hn⟩ := h_loc_17555 y hy hy0
    exact ⟨n, by rw [h_loc_12280, h_loc_12280, hn]⟩
  have h_loc_11972 : ∀ z : M, z ≠ 0 → ∃ n : ℕ, Valued.v (ι ϖ) ^ n < Valued.v z := by
    intro z hz
    obtain ⟨a, ⟨w, rfl⟩, ha⟩ :=
      exists_same_valuation_of_mem_closure (UniformSpace.Completion.denseRange_coe z) hz
    have hw : ι (WithVal.equiv v w) = (w : M) := rfl
    have hw0 : WithVal.equiv v w ≠ 0 := by
      rintro h
      apply hz
      rw [← (Valued.v : Valuation M O.ValueGroup).zero_iff, ← ha, ← hw, h, map_zero, map_zero]
    obtain ⟨n, hn⟩ := h_loc_4799 _ hw0
    refine ⟨n, ?_⟩
    rw [← ha, ← hw, h_loc_12280, h_loc_12280]
    exact hn
  let d : M → M := fun m => if h : ∃ y : F, ι y = m then ι (D h.choose) else 0
  have hd : ∀ y ∈ F, d (ι y) = ι (D y) := by
    intro y hy
    have h : ∃ y' : F, ι y' = ι y := ⟨⟨y, hy⟩, rfl⟩
    simp only [d, h, ↓reduceDIte]
    rw [ι.injective h.choose_spec]
  have h_le_1245 : ∀ a ∈ A, d a ∈ A := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := (h_iff_13 a).1 ha
    rw [hd y hy]
    exact (h_iff_13 _).2 ⟨D y, hDF y hy, rfl⟩
  have log_height_add_le_of_finrank_le : ∀ a ∈ A, ∀ b ∈ A, d (a + b) = d a + d b := by
    intro a ha b hb
    obtain ⟨y, hy, rfl⟩ := (h_iff_13 a).1 ha
    obtain ⟨z, hz, rfl⟩ := (h_iff_13 b).1 hb
    rw [← map_add, hd _ (F.add_mem hy hz), hd y hy, hd z hz, map_add, map_add]
  have hmul : ∀ a ∈ A, ∀ b ∈ A, d (a * b) = a * d b + b * d a := by
    intro a ha b hb
    obtain ⟨y, hy, rfl⟩ := (h_iff_13 a).1 ha
    obtain ⟨z, hz, rfl⟩ := (h_iff_13 b).1 hb
    rw [← map_mul, hd _ (F.mul_mem hy hz), hd y hy, hd z hz, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul]
  have aeval_smul_of_homogeneous_2 : ∀ (c : L'), ∀ a ∈ A, d (algebraMap L' M c * a) = algebraMap L' M c * d a := by
    intro c a ha
    obtain ⟨y, hy, rfl⟩ := (h_iff_13 a).1 ha
    have hc : algebraMap L' M c = ι (algebraMap L' K' c) := rfl
    rw [hc, ← map_mul, hd _ (F.mul_mem (F.algebraMap_mem c) hy), hd y hy, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, map_mul]
  have hbound : ∀ a ∈ A, Valued.v (d a) ≤ Valued.v a := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := (h_iff_13 a).1 ha
    rw [hd y hy, h_loc_12280, h_loc_12280]
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]
    · have h1 : v (y⁻¹ * D y) ≤ 1 := (O.valuation_le_one_iff _).2 (exh_100 y hy hy0)
      have h2 : D y = y * (y⁻¹ * D y) := by rw [← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
      rw [h2, map_mul]
      exact mul_le_of_le_one_right' h1
  obtain ⟨h_le_8336, h_arg_750, h_arg_3692⟩ :=
    extend_derivation_to_completion A d h_le_1245 log_height_add_le_of_finrank_le hmul aeval_smul_of_homogeneous_2 hbound
  refine ⟨M, inferInstance, subring_algebra, is_algebraic_of_integral_generators, tower_1,
    (Valued.v : Valuation M O.ValueGroup).valuationSubring,
    induced_intermediate_field A, h_le_8336, ?_, le_induced_intermediate_field A, ?_,
    is_dvr_of_valuation_zpowers A h_mem_2018 uniformizer_ne_zero_1 h_loc_6046 h_exists_177,
    complete_field_uniformizer_criterion A h_mem_2018 uniformizer_ne_zero_1 h_loc_6046 h_exists_177 h_loc_11972, ?_⟩
  · ext x
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    change Valued.v (ι x) ≤ 1 ↔ x ∈ O
    rw [h_loc_12280]
    exact O.valuation_le_one_iff x
  · intro y hy
    exact (h_arg_750 _ ((h_iff_13 _).2 ⟨y, y.2, rfl⟩) hy).trans (hd y y.2)
  · intro y hy0
    rw [Valuation.mem_valuationSubring_iff]
    have h_loc_1219 : Valued.v (y : M) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]
      exact fun h => hy0 (Subtype.ext h)
    have hcoe : ((y⁻¹ * h_le_8336 y : induced_intermediate_field A) : M) = (y : M)⁻¹ * (h_le_8336 y : M) := by
      push_cast; rfl
    rw [hcoe, map_mul, map_inv₀]
    calc (Valued.v (y : M))⁻¹ * Valued.v ((h_le_8336 y : induced_intermediate_field A) : M)
        ≤ (Valued.v (y : M))⁻¹ * Valued.v (y : M) := by gcongr; exact h_arg_3692 y
      _ = 1 := inv_mul_cancel₀ h_loc_1219

end w_arith.AbelianHeights_1
