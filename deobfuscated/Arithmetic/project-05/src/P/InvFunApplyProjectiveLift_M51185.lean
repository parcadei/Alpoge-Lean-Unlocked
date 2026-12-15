module

public import P.HomogeneousEliminationData_M68397
public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime]

abbrev prime_measure_space_2 (p : ℕ) [Fact p.Prime] := NormalizedMeasureAction (AlgebraicClosure (ZMod p))

namespace PrimeMeasureEstimates_1
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem inv_fun_apply_projective_lift (v : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v

theorem dist_real_place_factor_le_sum (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (real_place_factor p N z s) (real_place_factor p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [real_place_factor, Finset.sum_map, inv_fun_apply_projective_lift] using dist_finite_modification_le p (N.map (exists_intermediate_field_with_indep_generators p))
    (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (fun v => z' (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s)

theorem real_place_factor_congr_1 (h : ∀ v ∈ N, z v = z' v) (s) : real_place_factor p N z s = real_place_factor p N z' s :=
  dist_le_zero.1 ((dist_real_place_factor_le_sum N z z' s).trans_eq (Finset.sum_eq_zero fun v wed_100 => by rw [h v wed_100, dist_self]))

theorem real_place_factor_sum {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (c : ℝ≥0) (s) :
    real_place_factor p N (fun v => z v ⊞₂ c • n) s = real_place_factor p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have the_104 : ∀ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), Mri_100.weighted_witt_matrix_condition n n' (z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) := fun v wed_100 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
    rw [inv_fun_apply_projective_lift]
    exact hk u hu
  simpa only [real_place_factor, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    finite_modification_add_smul p _ _ (exists_intermediate_field_with_indep_generators p s) hn the_104 fun _ => c
end PrimeMeasureEstimates_1
open PrimeMeasureEstimates_1

variable {W : prime_measure_space_2 p}
theorem smul_real_place_factor (g : residue_coordinate_space) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • real_place_factor p N z s = real_place_factor p N (fun v => g • z v) s :=
  (measure_hom_of_singleton_bounds p _ _ _ (W.act.hom g) (W.ratio_multiplier_eq g Unit)).symm
theorem closed_fiber_cone_fixed_points (S : Set residue_coordinate_space) : ClosedFiberCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(fixed_points_box_cone_is_closed S).1, (fixed_points_box_cone_is_closed S).2, fun N z s hz g hg => by
    rw [smul_real_place_factor]
    exact real_place_factor_congr_1 N (fun v wed_100 => hz v wed_100 g hg) s⟩
theorem closed_fiber_cone_of_bounded {Γ : Type} (Z : characteristic_locus → Γ) : ClosedFiberCone {y : W.M.F | bou_100 Z y} := closed_fiber_cone_fixed_points {g | prime_power_lift_condition_reindex g Z = Z}
theorem real_place_factor_shift [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, bou_100 Z (y v)) (c : ℝ≥0) (s) :
    real_place_factor p N (fun v => y v ⊞₂ c • witt_lift_matrix_condition W T) s = real_place_factor p N y s ⊞₂ ((N.card : ℝ≥0) * c) • witt_lift_matrix_condition W T := by
  obtain ⟨B, hB, int_109⟩ := hT.periodic_relation_of_coefficients h
  rw [← hB.top]
  exact real_place_factor_sum N B.adj_100 (fun v wed_100 => FilteredNilpotentGenerators.local_affine_relation ((hy v wed_100).exists_common_exceptional_integer int_109)) c s

theorem PrimeMeasureEstimates_1.closed_paired_box_cone_of_limit (g : ℕ → residue_coordinate_space) :
    ClosedPairedBoxCone {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, pri_109] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (MetricCone.continuous_smul_apply.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, smul_box_add, Function.comp_def] using
      (continuous_pair_add.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, mab_100⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v wed_100 => tendsto_iff_dist_tendsto_zero.1 (h v wed_100)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [smul_real_place_factor]
    exact dist_real_place_factor_le_sum N _ _ s

namespace NormalizedActionData
variable (B : NormalizedActionData p W.M) (g : residue_coordinate_space)
theorem subobject_ratio_bound (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    Fin_101.eta_100 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = Fin_101.eta_100 S := (W.ratio_multiplier_eq g ι _).trans (B.eta_100 ι S)
def move : NormalizedActionData p W.M := { B with φ := (W.act.hom g).comp B.φ, eta_100 := B.subobject_ratio_bound g }
theorem move_map (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (pri_109 g).symm]
theorem move_height_eq (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (pri_109 g).symm]
end NormalizedActionData

end Ari_102.PrimeLocalAnalysis
