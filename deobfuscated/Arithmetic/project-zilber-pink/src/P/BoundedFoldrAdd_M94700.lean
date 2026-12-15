module
public import P.InvariantPairApproximation_M30483
public import P.InvariantPairPrimeApproximation_M63448
public import P.UniformizationCoord_M01095
public import P.TendstoOfFlatValuationTransfer_M08107

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem bounded_foldr_add {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι Γ : Type} (Z : characteristic_locus → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, bou_100 Z (u i)) : bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem uniform_residue_family_estimate_1 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, nonnegative_function_family_bound n (a i))
    {E : ι → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 (fun o i => E i o)) :
    isi_100 (prime_power_fiber_scaling_finset_sum s fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.sum_100 P n (a i) (a i) := by
  have hcone : (fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i)) =
      fun i => (w.exists_derivation_over_algebraic_extension.core P).exi_102 (sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a i) (E i)) := by
    funext i
    unfold com_125.FlatUltrafilterModel.con_100
    rw [dif_pos h7]
  rw [hcone, ← Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P) s fun i => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a i) (E i), ((w.exists_derivation_over_algebraic_extension.core P).preserves_pairing_and_invariant _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.sum_100 P n (a i) (a i)]
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, nonnegative_function_family_bound n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, norm_add_sq_1]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.exists_derivation_over_algebraic_extension.sys P h7).cone_additive_and_bounded (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE i)).2 _
      (Cone.cone_of_nonnegative_family (w.exists_derivation_over_algebraic_extension.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      siegel_uniformization_1.indep_of_distinct_indices hE fun t h => hi (h ▸ t.2)
    have hfix := bounded_foldr_add (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.exists_derivation_over_algebraic_extension.sys P h7).cone_additive_and_bounded (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE j)).2 _
          (Cone.cone_of_nonnegative_family (w.exists_derivation_over_algebraic_extension.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [bilinear_form_eq_zero_of_indep hind hN.1 hN.2 hfix, ← pairing_self_eq_norm_sq,
      Cone.bilinear_sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11
