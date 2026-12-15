module

public import P.HomogeneousEliminationData_M89851
public import P.DistLeOfObservableFamilyClose_M80661

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (F H eta_100 φ)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (FilteredNilpotentGenerators witt_lift_matrix_condition ClosedFiberCone ClosedPairedBoxCone bou_100 Indep)
export _root_.Ari_102.PrimeLocalAnalysis (characteristic_locus residue_coordinate_space siegel_uniformization_1 fixed_points_box_cone_is_closed smul_box_add pri_109)
export _root_.Ari_102.PrimeLocalAnalysis (finite_point_modification_congr measure_hom_of_singleton_bounds finite_modification_add_smul dist_finite_modification_le exists_intermediate_field_with_indep_generators prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (local_affine_relation adj_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime]

abbrev prime_measure_space_2 (p : ℕ) [Fact p.Prime] := NormalizedMeasureAction (AlgebraicClosure (ZMod p))

namespace PrimeMeasureEstimates_1

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem dist_real_place_factor_le_sum (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (real_place_factor p N z s) (real_place_factor p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (dist_finite_modification_le p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective _]

theorem real_place_factor_congr_1 (h : ∀ v ∈ N, z v = z' v) (s) : real_place_factor p N z s = real_place_factor p N z' s := by
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
  simp only [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective w, h w hw]

theorem real_place_factor_sum {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v))
    (c : ℝ≥0) (s) :
    real_place_factor p N (fun v => z v ⊞₂ c • n) s = real_place_factor p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p),
      Mri_100.weighted_witt_matrix_condition n n' (z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := by
    rintro _ wed_100; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    simpa [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective w] using hk w hw
  unfold real_place_factor
  rw [finite_modification_add_smul p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end PrimeMeasureEstimates_1

open PrimeMeasureEstimates_1

variable {W : prime_measure_space_2 p}

theorem smul_real_place_factor (g : residue_coordinate_space) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • real_place_factor p N z s = real_place_factor p N (fun v => g • z v) s :=
  (measure_hom_of_singleton_bounds _ _ _ _ (W.act.hom g) (W.ratio_multiplier_eq g Unit)).symm

theorem closed_fiber_cone_fixed_points (S : Set residue_coordinate_space) : ClosedFiberCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(fixed_points_box_cone_is_closed S).1, (fixed_points_box_cone_is_closed S).2, fun N z s hz g hg => by
    rw [smul_real_place_factor]; exact PrimeMeasureEstimates_1.real_place_factor_congr_1 N (fun v wed_100 => hz v wed_100 g hg) s⟩

theorem closed_fiber_cone_of_bounded {Γ : Type} (Z : characteristic_locus → Γ) : ClosedFiberCone {y : W.M.F | bou_100 Z y} :=
  closed_fiber_cone_fixed_points {g | prime_power_lift_condition_reindex g Z = Z}

theorem real_place_factor_shift [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, bou_100 Z (y v)) (c : ℝ≥0) (s) :
    real_place_factor p N (fun v => y v ⊞₂ c • witt_lift_matrix_condition W T) s = real_place_factor p N y s ⊞₂ ((N.card : ℝ≥0) * c) • witt_lift_matrix_condition W T := by
  obtain ⟨B, hB, hoff⟩ := hT.periodic_relation_of_coefficients h
  rw [← hB.top (W := W)]
  exact PrimeMeasureEstimates_1.real_place_factor_sum N (FilteredNilpotentGenerators.adj_100 B) (fun v wed_100 => FilteredNilpotentGenerators.local_affine_relation ((hy v wed_100).exists_common_exceptional_integer hoff)) c s

theorem PrimeMeasureEstimates_1.closed_paired_box_cone_of_limit (g : ℕ → residue_coordinate_space) :
    ClosedPairedBoxCone {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, pri_109] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((MetricCone.continuous_smul_apply.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [smul_box_add]; exact MetricCone.dist_translate_scaled_sum _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v wed_100 => tendsto_iff_dist_tendsto_zero.1 (h v wed_100))
    rw [smul_real_place_factor]; exact PrimeMeasureEstimates_1.dist_real_place_factor_le_sum N _ _ s

namespace NormalizedActionData
open _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData

variable (B : NormalizedActionData p W.M) (g : residue_coordinate_space)

theorem subobject_ratio_bound (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    Fin_101.eta_100 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = Fin_101.eta_100 S :=
  (W.ratio_multiplier_eq g ι _).trans (B.eta_100 ι S)

def move : NormalizedActionData p W.M := { B with φ := (W.act.hom g).comp B.φ, eta_100 := B.subobject_ratio_bound g }

theorem move_map (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold NormalizedActionData.F; split_ifs; exacts [rfl, (pri_109 g).symm]

theorem move_height_eq (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold NormalizedActionData.H; split_ifs; exacts [rfl, (pri_109 g).symm]

end NormalizedActionData

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
