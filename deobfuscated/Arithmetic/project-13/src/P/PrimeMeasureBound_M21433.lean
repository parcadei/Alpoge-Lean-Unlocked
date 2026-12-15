import P.PrimePowerEvaluation_M69035
import P.ComputableConstNat_M26400
import P.ComputableGrowthEstimate_M30835
import P.FiniteMeasureConditionHolds_M39891

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1

theorem prime_measure_bound_12 : prime_degree_bound_of_value_reconstruction := by
  intro h_loc_9143 ι _ _ dep n k eva_108 h_linIndep_45 hι hn
  have hnum : E.ConstantFamily_1.pairing_and_fueter_polya_error_bounds := E.ConstantFamily_1.local_measure_bound_holds E.ConstantFamily_1.extension_size_bound
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 eva_108) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := eva_108
    exact le_trans (h_linIndep_45 l).1 (h_linIndep_45 l).2
  have : Nonempty (PolynomialElimination_2.RelationTerm dep) := by
    obtain ⟨l⟩ := eva_108
    exact ⟨⟨(l, 0), (h_linIndep_45 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily_1.o097893 dep := Fintype.card_pos
  have h_loc_1268 : E.ConstantFamily_1.o097893 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PolynomialElimination_2.RelationTerm dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily_1.o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have h_loc_11950 : ∀ β : PolynomialElimination_2.RelationTerm dep, transform_germ_unique dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1).2
  obtain ⟨hε0, congruent_one_pow, h_arg_6581, h_le_8309⟩ := E.ConstantFamily_1.extension_size_bound.2 (E.ConstantFamily_1.o097893 dep) k hk
  obtain ⟨hA1, hN, hAF, h_loc_12629, h_loc_48⟩ := hnum (E.ConstantFamily_1.o097893 dep) n k hb1 hn1 hk
  obtain ⟨hA, wed_100, par⟩ := E.ConstantFamily_1.finite_measure_condition_holds_4 (PolynomialElimination_2.RelationTerm dep) (transform_germ_unique dep) n
    (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) hε0 h_arg_6581 hn1 h_loc_11950
  have core := h_loc_9143 dep n k eva_108 h_linIndep_45 hk (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) hε0 congruent_one_pow h_arg_6581 h_le_8309
    (E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    (E.ConstantFamily_1.error_scale (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    (E.ConstantFamily_1.fueter_polya_error_1 (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    (E.ConstantFamily_1.fueter_polya_error_2 (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k)) hA wed_100 par
  have hmono : (E.ConstantFamily_1.comparisonConstant_1 (E.ConstantFamily_1.o097893 dep) n k : ℝ) ≤ E.ConstantFamily_1.comparisonConstantDiagonal_1 k := by
    exact_mod_cast E.ConstantFamily_1.prime_measure_criterion _ _ _ _ _ _ h_loc_1268 hn le_rfl
  refine ⟨⟨E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k), E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k, hA, hε0⟩,
    hAF.trans hmono, congruent_one_pow, ?_, ?_, ?_⟩
  · show E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k / E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily_1.comparisonConstantDiagonal_1 k : ℝ) *
      (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k / E.ConstantFamily_1.pairing_error_bound (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_le_1890⟩ := core p W ζ ξ σ l Z w y hC hU hw ((h_loc_48.trans hmono).trans hσ) hp
    refine ⟨?_, h_le_1890⟩
    calc (1 : ℝ) ≤ E.ConstantFamily_1.comparisonConstant_1 (E.ConstantFamily_1.o097893 dep) n k *
          (E.ConstantFamily_1.fueter_polya_error_1 (E.ConstantFamily_1.o097893 dep) n (E.ConstantFamily_1.packing_coefficient_bound_1 (E.ConstantFamily_1.o097893 dep) k) / 2) := h_loc_12629
      _ ≤ E.ConstantFamily_1.comparisonConstantDiagonal_1 k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
