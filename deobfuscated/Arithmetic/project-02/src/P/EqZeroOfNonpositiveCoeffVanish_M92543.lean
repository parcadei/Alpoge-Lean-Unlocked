import P.ModelLiftingPrinciples_M83199
import P.EncardBoundedPolynomialPairsLe_M60493
import P.RemainderUniqueOfDvdSub_M95203
import P.ExistsHomogeneousRepresentatives_M17095
import P.ChartSeriesOrderBound_M64094
import P.EqZeroOfInjectiveWeightEval_M89879

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialInOneVariable

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1 w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients

variable {D : Type} [CommRing D] [IsDomain D]

theorem eq_zero_of_nonpositive_coeff_vanish (hB : number_field_absolute_value_comparison_2) (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D} {X : Fin 3 → D⸨X⸩}
    (hP : chart_series_condition δ G X) {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) :
    ∀ y ∈ exists_lift_of_reduction X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, h_loc_24386, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : plane_parametrization_condition X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', h_le_7456, e2⟩⟩ :=
    (DifferentialIntegration.curve_open_pair_data.PolynomialExpansion_2.exists_homogeneous_representatives c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨exists_weighted_homogeneous_monic_relation, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) exists_weighted_homogeneous_monic_relation
  have hyR : y ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range := by
    refine DifferentialIntegration.curve_open_pair_data.PolynomialRestriction.chart_series_order_bound h_loc_24386 hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, h_arg_4180⟩ := hyR
  have h_loc_4297 : aeval X K = y := h_arg_4180
  have h_le_4577 := homogenize_is_homogeneous (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, h_arg_7316, h_loc_5⟩ := DifferentialIntegration.curve_open_pair_data.EtaleChartComparison.exists_homogeneous_division_remainder hδ hG h1 h_le_4577
  obtain ⟨Q', H0, h_ne_zero_173, h_arg_11951, h_mem_2347⟩ := DifferentialIntegration.curve_open_pair_data.EtaleChartComparison.exists_homogeneous_division_remainder hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) h_loc_5
    rw [aeval_weighted_homogenization_1 hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, h_loc_4297]
  have h_mem_2425 : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) h_mem_2347
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set padic_field_derivation := K.totalDegree
  set F : CommonFormallyEtaleHypersurfaceChart D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ padic_field_derivation * H0 with h_loc_13165
  have h_loc_577 : F.IsHomogeneous (N + padic_field_derivation) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 padic_field_derivation).mul h_ne_zero_173
  have h_diff_80 : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_arg_7316
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_arg_11951
  have hF0 : aeval X F = 0 := by
    rw [h_loc_13165, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, h_mem_2425, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have h_loc_4150 := DifferentialIntegration.curve_open_pair_data.PolynomialDomain.eq_zero_of_injective_weight_eval hK ⟨hG, hS, h1, h_loc_24386, hX1, ρ, hρ⟩ h_loc_577 h_diff_80 hF0
  have h_loc_5482 : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ padic_field_derivation * H0 := sub_eq_zero.mp h_loc_4150
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 padic_field_derivation := by
    intro m hm
    have eva_108 : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [h_loc_5482, X_pow_eq_monomial, coeff_monomial_mul'] at eva_108
    split_ifs at eva_108 with hle
    · have hdm : m 0 + m 1 + m 2 = padic_field_derivation := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have h_le_3549 := Finsupp.le_def.mp hle 1
      simp at h_le_3549
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl eva_108
  have h_loc_7093 : K0 = monomial (Finsupp.single 1 padic_field_derivation) (K0.coeff (Finsupp.single 1 padic_field_derivation)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra eva_108
      exact h (hsupp m (mem_support_iff.mpr eva_108)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 padic_field_derivation)) := by
    rw [← vK]
    conv_lhs => rw [h_loc_7093]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 padic_field_derivation) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialInOneVariable
