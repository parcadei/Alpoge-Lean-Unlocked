module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.FiltrationPairingNonneg_M95757
public import P.FiltrationSumProjection_M65838
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.AevalPreservesCongruence_M34102

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6
open Ari_102 MetricCone Had_100

namespace FieldDensity_1

theorem integral_controlled_product_step {M : Type*} [CompleteValuedLattice M] {x z : Mri_100 M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.BoundedFiltration R) (h_mem_2367 : z.BoundedFiltration R) :
    ∫ a, Con_101.is_term_conditional_prod (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), Con_101.is_term_conditional_prod (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => Con_101.is_term_conditional_prod (x.step a) (z.step a) with hf
  have hint : Integrable f := ContinuousMeasures.integrable_step_product x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have com_102 : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, h_mem_2367.low a h1, Con_101.controlled_product_self]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, h_mem_2367.high a h2, Con_101.controlled_product_self]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have nor_101 : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => com_102 j

end FieldDensity_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem residue_image_distance_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (q : PadicComplexValuation L)
    (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k) (hE : E.IsValuationRingSpecialization q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.map_105 q (E.exi_107.exi_113 ((p.1 : L), (p.2 : L)))) (E'.exi_107.exi_113 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
        Con_101.is_term_conditional_prod ((h.res q).red ((E.exi_107.exi_113 ((p.1 : L), (p.2 : L))).step (E.arithmetic_compatibility_of_three_comparisons - j)))
          ((E'.exi_107.exi_113 (q.1.ι p.1, q.1.ι p.2)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.exi_107.exi_113 ((p.1 : L), (p.2 : L)) with hy
  set z := E'.exi_107.exi_113 (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by
    simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hE.2.2]
  have hyI : weighted_atlas_transform.is_bounded_integral_filtration y E.arithmetic_compatibility_of_three_comparisons := weighted_atlas_transform.Data_1.integral_filtration_at_infty E.toData_1 hp0
  have hzI : weighted_atlas_transform.is_bounded_integral_filtration z E.arithmetic_compatibility_of_three_comparisons := by
    rw [← h_loc_4634]
    exact weighted_atlas_transform.Data_1.integral_filtration_at_infty E' hq
  have hxs : ∀ a, (h.map_105 q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [MaskedCoefficientBounds.map_105, Field.GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (Con_101.eq_of_rel_add_rel_eq_zero ?_).symm
    rw [Con_101.relative_value_eq_sub_of_le bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).eventually_exists_bounded_ratio_multiplier_1 (⊥ : h.W.M.Sub Unit)
    rw [← Fin_101.val_eq_ratio_multiplier, ← Fin_101.val_eq_ratio_multiplier] at e
    rw [e]
    simp only [Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero]
  have h_loc_1835 := hyI.exists_computable_growth_exponent
  have h_mem_2367 := hzI.exists_computable_growth_exponent
  have hxW : (h.map_105 q y).BoundedFiltration E.arithmetic_compatibility_of_three_comparisons :=
    ⟨fun a ha => by rw [hxs, h_loc_1835.low a ha, (h.res q).red_top],
      fun a ha => by rw [hxs, h_loc_1835.high a ha, hbot]⟩
  have hx' : ∀ a, (h.map_105 q y).step a = (h.map_105 q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := Mri_100.second_moment_sub_le_integral_dist hxW h_mem_2367
  rw [← ContinuousMeasures.integral_step_distance_eq_integral_abs_sub, FieldDensity_1.integral_controlled_product_step hx' hzI.1 hxW h_mem_2367] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      Con_101.is_term_conditional_prod ((h.res q).red (y.step (E.arithmetic_compatibility_of_three_comparisons - j))) (z.step (E.arithmetic_compatibility_of_three_comparisons - j)) :=
    Finset.sum_nonneg fun j _ => Con_101.controlled_product_nonneg_1 _ _
  have hlo_118 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end com_125.Field.AdelicMeasure_6
