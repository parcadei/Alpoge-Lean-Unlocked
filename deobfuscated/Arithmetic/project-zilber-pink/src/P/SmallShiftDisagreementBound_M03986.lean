module
public import P.FlatUltrafilterModel_M04735
public import P.MeasureOrLeAdd_M95603
public import P.ModularTransformOfLt_M91621

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem exists_residue_pair {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → ZMod q₁} {Y : characteristic_locus → ZMod specialize_first_variable}
    (hXY : siegel_uniformization_1 (exi_114 X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (h_loc_22842 : m ≤ specialize_first_variable) :
    ∃ E₆ E' : characteristic_locus → ZMod m, siegel_uniformization_1 (exi_114 E₆ E') ∧
      Indep E' (exi_114 (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) E₆) ∧
      thi_100 (fun ω => E₆ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      thi_100 (fun ω => E' ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) ≤ (m : ℝ) / specialize_first_variable := by
  classical
  obtain ⟨hX, hY, h_loc_3972⟩ := uniform_pair_iff.1 hXY
  set Z : characteristic_locus → ZMod q₁ := valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω with h_arg_7554
  have int_109 : siegel_uniformization_1 Z ∧ Indep Z Y := by
    exact Indep.finite_polynomial_system_estimate hX h_loc_3972 fun y : ZMod specialize_first_variable => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨h_arg_2362, h_arg_11530, h_arg_7611⟩ := exists_independent_subset_rank_bound (ZMod m) hXY.1
  obtain ⟨F', hF', h_arg_14370⟩ := exists_independent_subset_rank_bound (ZMod m) (hXY.1.exi_114 h_arg_11530.1)
  have hA : siegel_uniformization_1 (exi_114 (exi_114 Z Y) h_arg_2362) := by
    refine uniform_pair_iff.2 ⟨uniform_pair_iff.2 ⟨int_109.1, hY, int_109.2⟩, h_arg_11530, ?_⟩
    refine (h_arg_7611.symm).mono ?_ (FiniteMeasureModels.random_variable_relation_refl _)
    intro ω ω' e
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    simp [h_arg_7554, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e.1, e.2]
  have hB : siegel_uniformization_1 (exi_114 (exi_114 (exi_114 Z Y) h_arg_2362) F') := by
    refine uniform_pair_iff.2 ⟨hA, hF', ?_⟩
    refine (h_arg_14370.symm).mono ?_ (FiniteMeasureModels.random_variable_relation_refl _)
    intro ω ω' e
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    simp [h_arg_7554, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod specialize_first_variable) × ZMod m) × ZMod m ≃ (ZMod specialize_first_variable × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : siegel_uniformization_1 (exi_114 (exi_114 Y F') (exi_114 Z h_arg_2362)) := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hB eqv
    exact this
  obtain ⟨h_loc_23447, h_loc_12230, hind⟩ := uniform_pair_iff.1 hC
  obtain ⟨-, -, h_arg_12048⟩ := uniform_pair_iff.1 h_loc_12230
  obtain ⟨-, -, h_arg_8033⟩ := uniform_pair_iff.1 h_loc_23447
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := ResidueMeasures_2.modular_coordinate_transform_1 m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z h_arg_2362 with h_ne_zero_670
  set E' := ResidueMeasures_2.modular_coordinate_transform_1 m (specialize_first_variable / m) (fun v : ℕ => (v : ZMod m)) Y F' with hle_121
  have u₆ : siegel_uniformization_1 E₆ := ResidueMeasures_2.modular_transform_fiber (ZMod.card m) (Nat.mul_div_le q₁ m) hψ int_109.1 h_arg_11530 h_arg_12048
  have u' : siegel_uniformization_1 E' := ResidueMeasures_2.modular_transform_fiber (ZMod.card m) (Nat.mul_div_le specialize_first_variable m) hψ hY hF' h_arg_8033
  have f₆ : observable_relation (exi_114 (exists_uniform_adjoint_residual_bound Z) E₆) (exi_114 Z h_arg_2362) := by
    intro ω ω' e
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    simp [h_ne_zero_670, ResidueMeasures_2.modular_coordinate_transform_1, exists_uniform_adjoint_residual_bound, e.1, e.2]
  have f' : observable_relation E' (exi_114 Y F') := by
    intro ω ω' e
    simp only [exi_114, Prod.mk.injEq] at e
    simp [hle_121, ResidueMeasures_2.modular_coordinate_transform_1, e.1, e.2]
  have h_inj_21 : Indep E' (exi_114 (exists_uniform_adjoint_residual_bound Z) E₆) := hind.mono f' f₆
  have h_loc_22572 : Indep E₆ E' := (h_inj_21.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation (exists_uniform_adjoint_residual_bound Z) E₆)).symm
  refine ⟨E₆, E', uniform_pair_iff.2 ⟨u₆, u', h_loc_22572⟩, h_inj_21, ?_, ?_⟩
  · refine (ResidueMeasures_2.event_measure_mono_of_imp (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_ne_zero_670, ResidueMeasures_2.modular_transform_of_lt hlt]
      simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, ZMod.natCast_mod]
    · rw [ResidueMeasures_2.uniform_tail_probability int_109.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (ResidueMeasures_2.event_measure_mono_of_imp (B := fun ω => m * (specialize_first_variable / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [hle_121, ResidueMeasures_2.modular_transform_of_lt hlt]
      simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, ZMod.natCast_mod]
    · rw [ResidueMeasures_2.uniform_tail_probability hY (Nat.mul_div_le specialize_first_variable m)]
      have h1 : specialize_first_variable - m * (specialize_first_variable / m) < m := by
        have := Nat.mod_lt specialize_first_variable hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < specialize_first_variable := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne specialize_first_variable)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem small_shift_disagreement_bound {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → ZMod q₁} {Y : characteristic_locus → ZMod specialize_first_variable}
    (hXY : siegel_uniformization_1 (exi_114 X Y)) {m : ℕ} [NeZero m] {E₆ E' : characteristic_locus → ZMod m} (v : ℕ) (wed_100 : v ≤ 6) :
    thi_100 (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound Y ω)) ω) ≤
      thi_100 (fun ω => E₆ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) ω) +
        thi_100 (fun ω => E' ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) + 12 * (specialize_first_variable : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := uniform_pair_iff.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound Y ω)) ω →
      (E₆ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) ω ∨ E' ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) ∨
        q₁ - 6 * specialize_first_variable ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < specialize_first_variable := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ wed_100
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (valuation_of_directional_difference X (fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have elliptic_quotient_parameter : (valuation_of_directional_difference X (fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((valuation_of_directional_difference X (fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((valuation_of_directional_difference X (fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, elliptic_quotient_parameter]
    push_cast [Nat.cast_sub wed_100]
    ring
  have hW : thi_100 (fun ω => q₁ - 6 * specialize_first_variable ≤ (X ω).val) ≤ 12 * (specialize_first_variable : ℝ) / q₁ := by
    rw [ResidueMeasures_2.uniform_tail_probability hX (Nat.sub_le q₁ (6 * specialize_first_variable))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * specialize_first_variable) ≤ 12 * specialize_first_variable := by omega
    exact_mod_cast h12
  exact (ResidueMeasures_2.event_measure_mono_of_imp key).trans ((ResidueMeasures_2.measure_or_le_add _ _).trans
    (add_le_add (ResidueMeasures_2.measure_or_le_add _ _) hW))

end com_125
