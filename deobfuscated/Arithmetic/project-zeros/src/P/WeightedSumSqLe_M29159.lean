module

public import P.FiniteMeasureScaleBounds_M03453
public import P.CoordinatesOfWeightOperator_M75473
public import P.ExistsChartForParameterFiber_M97304
public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.FiltrationEstimateOfIndep_M23301

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.ModularIntegralBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem weighted_sum_sq_le_1 {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ResidueCellEstimate w sc q (a x))
    (hζ : ∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) (X : characteristic_locus → σ → ZMod q) (hX : siegel_uniformization_1 X) :
    isi_100 ((Inv_100.wei_100 fun x => (ζ x).toInv_100).Y X) ^ 2 ≤
      ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : siegel_uniformization_1 fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := joint_iff_marginals_and_independence.1 hX'
  have hreg := (filtration_estimate_of_indep (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (Inv_100.wei_100 fun x => (ζ x).toInv_100).Y X = prime_power_fiber_scaling_finset_sum Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).norm_sq_eq_step_sum _ (hu x)
  linarith [le_abs_self (isi_100 ((ζ x).Y fun o => X o x) ^ 2 - profile_comparison sc.n (a x) (a x))]

theorem marked_fiber_scale_estimate {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : AdmissibleScale Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ResidueCellEstimate w sc q (a x)) (hζ : ∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x))
    (v : marked_geometric_fiber) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q') (int_109 : siegel_uniformization_1 Z) :
    isi_100 ((change_box_modulus v q' (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z) ^ 2 ≤
      ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card (AdmissibleScale Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card (AdmissibleScale Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (scale_threshold β r : ℝ≥0)
  set Y := Inv_100.wei_100 fun x => (ζ x).toInv_100
  have hS : 0 ≤ S := by
    have hpos : ∀ X : characteristic_locus → AdmissibleScale Φ β r → ZMod q, siegel_uniformization_1 X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (weighted_sum_sq_le_1 ζ hζ X hX)
    by_cases h : ∃ X : characteristic_locus → AdmissibleScale Φ β r → ZMod q, siegel_uniformization_1 X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, profile_comparison sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold profile_comparison
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) / sc.T := by
        have := sc.hundred_le_thirtieth_power
        positivity
      linarith
  have hF : specialized_height_data (Inv_100.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold specialized_height_data
    split_ifs with h
    · change isi_100 (ρ • Y.Y h.choose) ≤ _
      rw [gauss_valuation_smul]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (matrix_norm_nonneg _)]
      exact Real.sqrt_le_sqrt (weighted_sum_sq_le_1 ζ hζ _ h.choose_spec)
    · positivity
  have hE : isi_100 ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => q') v (2 * r : ℝ≥0) (Inv_100.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← siegel_value_eq_of_uniformization _ Z int_109]
    exact (complex_period_condition.height_coordinate_factor_le _ _ _).trans hF
  have hL : isi_100 ((change_box_modulus v q' Y).Y Z) ≤ Real.sqrt S := by
    change isi_100 (ρ⁻¹ • _) ≤ _
    rw [gauss_valuation_smul]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * isi_100 ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => q') v (2 * r : ℝ≥0) (Inv_100.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc isi_100 ((change_box_modulus v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) hL 2
    _ = S := Real.sq_sqrt hS

theorem inv_scale_le_error_sq {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem residue_card_bound : ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q measure_index_size : ℕ} [NeZero q] [NeZero measure_index_size] {a : AdmissibleScale Φ β r → ℕ → ℝ → ℝ≥0},
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q (a x), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
      ∀ (v : marked_geometric_fiber) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size), siegel_uniformization_1 Z →
        isi_100 ((change_box_modulus v measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z) ^ 2 ≤
          ∑ x, com_125.profile_comparison sc.n (a x) (a x) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q measure_index_size _ _ a hT _ ζ hζ v Z int_109
  have h := marked_fiber_scale_estimate ζ hζ v Z int_109
  have hc : (0 : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (AdmissibleScale Φ β r) : ℝ) / sc.T ≤ 1 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_scale_le_error_sq hT) hc
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.ModularIntegralBounds
