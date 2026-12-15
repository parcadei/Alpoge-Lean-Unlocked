import P.FiniteCriterionOfMeasureConditions_M99771

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

theorem measure_criterion_of_prime_residues (h0 : G.PrimeResiduePrinciples) (h1 : finite_family_measure_condition_1) (h2 : finite_measure_additivity) (h3 : finite_measure_monotonicity) (h4 : finite_measure_normalization) (h5 : finite_measure_comparison_2)
    (abv_100 : finite_measure_invariance) (h7 : finite_measure_product) (h_loc_9582 : finite_measure_projection) (h_loc_102 : finite_measure_restriction) (hlo_156 : finite_measure_extension) (h_loc_5274 : finite_measure_bound_2) (h12 : finite_measure_compatibility) (h13 : affine_relation_system_with_error_bounds)
    (h_le_3817 : prime_measure_condition_3) (h_lt_190 : prime_measure_condition_2) (h_lt_382 : local_measure_bound_2) (h_loc_7572 : prime_measure_convergence) : w_arith.E.weighted_residue_sum_error_bound comparisonConstantDiagonal_1 := by
  have h_loc_10521 : finite_measure_condition_29 := finite_criterion_of_measure_conditions h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12
  have hnum : pairing_and_fueter_polya_error_bounds := h_lt_382 h_lt_190
  intro ι _ _ dep n k eva_108 h_linIndep_45 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 eva_108) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := eva_108
    exact le_trans (h_linIndep_45 l).1 (h_linIndep_45 l).2
  haveI : Nonempty (Pri_101.PolynomialElimination_2.RelationTerm dep) := by
    obtain ⟨l⟩ := eva_108
    exact ⟨⟨(l, 0), (h_linIndep_45 l).1⟩⟩
  have hb1 : 1 ≤ o097893 dep := Fintype.card_pos
  have h_loc_1268 : o097893 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : Pri_101.PolynomialElimination_2.RelationTerm dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have h_loc_11950 : ∀ β : Pri_101.PolynomialElimination_2.RelationTerm dep, Pri_101.prime_power_bound_condition.transform_germ_unique dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2
  obtain ⟨hε0, congruent_one_pow, h_arg_6581, h_le_8309⟩ := h_lt_190.2 (o097893 dep) k hk
  obtain ⟨analytic_geometry, -⟩ := h_lt_190.1 (o097893 dep) hb1
  obtain ⟨-, hN, hAF, h_loc_12629, h_loc_48⟩ := hnum (o097893 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) := (hnum (o097893 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, wed_100, par⟩ := h13 (Pri_101.PolynomialElimination_2.RelationTerm dep) (Pri_101.prime_power_bound_condition.transform_germ_unique dep) n
    (packing_coefficient_bound_1 (o097893 dep) k) hε0 h_arg_6581 hn1 h_loc_11950
  have core := h_le_3817 h0 dep n k eva_108 h_linIndep_45 hk (pairing_bound_1 (o097893 dep)) (packing_coefficient_bound_1 (o097893 dep) k) hε0 analytic_geometry (h_loc_10521 dep) congruent_one_pow h_arg_6581 h_le_8309
    (pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k)) (error_scale (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k))
    (fueter_polya_error_1 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k)) (fueter_polya_error_2 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k)) hA wed_100 par
  have hmono : (comparisonConstant_1 (o097893 dep) n k : ℝ) ≤ comparisonConstantDiagonal_1 k := by
    exact_mod_cast h_loc_7572 _ _ _ _ _ _ h_loc_1268 hn le_rfl
  refine ⟨⟨pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k), packing_coefficient_bound_1 (o097893 dep) k, hA, hε0⟩, hAF.trans hmono, congruent_one_pow, ?_, ?_, ?_⟩
  · show packing_coefficient_bound_1 (o097893 dep) k / pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal_1 k : ℝ) * (packing_coefficient_bound_1 (o097893 dep) k / pairing_error_bound (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_loc_48.trans hmono).trans hσ
    obtain ⟨hl, h_le_1890⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_le_1890⟩
    calc (1 : ℝ) ≤ comparisonConstant_1 (o097893 dep) n k * (fueter_polya_error_1 (o097893 dep) n (packing_coefficient_bound_1 (o097893 dep) k) / 2) := h_loc_12629
      _ ≤ comparisonConstantDiagonal_1 k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end w_arith.E.ConstantFamily_1
