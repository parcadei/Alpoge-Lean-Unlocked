module

public import P.TendstoDistLift_M87442
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace pointed_metric_ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricCone (X i)] {s : I → ℝ}
theorem scaled_sequence_eventually_bounded (a : ℝ≥0) (x : BoundedScaledSequence 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h := MetricCone.gauss_valuation_smul a (x.val i)
  simp only [MetricCone.isi_100] at h
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def scale_bounded_sequence (a : ℝ≥0) (x : BoundedScaledSequence 𝒰 X (fun _ => 0) s) : BoundedScaledSequence 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, scaled_sequence_eventually_bounded a x⟩
private theorem dist_scaled_sequences (a : ℝ≥0) (x y : BoundedScaledSequence 𝒰 X (fun _ => 0) s) :
    dist (mk (scale_bounded_sequence a x)) (mk (scale_bounded_sequence a y)) = a * dist (mk x) (mk y) := by
  refine tendsto_nhds_unique (tendsto_dist_lift _ _) (((tendsto_dist_lift x y).const_mul (a : ℝ)).congr
    fun i => ?_)
  show _ = |s i| * dist (a • x.val i) (a • y.val i)
  rw [MetricCone.dist_smul_smul]
  ring
theorem scale_respects_inseparable (a : ℝ≥0) (x y : BoundedScaledSequence 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (scale_bounded_sequence a x) = mk (scale_bounded_sequence a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  rw [← dist_eq_zero, dist_scaled_sequences, hxy, dist_self, mul_zero]
def smul (a : ℝ≥0) : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s → pointed_metric_ultralimit 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (scale_bounded_sequence a x)) (scale_respects_inseparable a)
def exists_bounded_local_ideal_expansion : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem ultralimit_one_smul (x : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective_1 x
  show mk (scale_bounded_sequence 1 x) = mk x
  exact ideal_sheaf_data_congr (Eventually.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem ultralimit_mul_smul (a b : ℝ≥0) (x : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) :
    smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := mk_surjective_1 x
  show mk (scale_bounded_sequence (a * b) x) = mk (scale_bounded_sequence a (scale_bounded_sequence b x))
  exact ideal_sheaf_data_congr (Eventually.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) : smul 0 x = exists_bounded_local_ideal_expansion := by
  obtain ⟨x, rfl⟩ := mk_surjective_1 x
  show mk (scale_bounded_sequence 0 x) = mk ⟨fun _ => 0, 0, by simp⟩
  exact ideal_sheaf_data_congr (Eventually.of_forall fun i => MetricCone.zero_smul' (x.val i))
theorem dist_smul_smul_1 (a : ℝ≥0) (x y : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := mk_surjective_1 x
  obtain ⟨y, rfl⟩ := mk_surjective_1 y
  exact dist_scaled_sequences a x y
theorem dist_smul_same_point (a b : ℝ≥0) (x : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x exists_bounded_local_ideal_expansion := by
  obtain ⟨x, rfl⟩ := mk_surjective_1 x
  refine tendsto_nhds_unique (tendsto_dist_lift (scale_bounded_sequence a x) (scale_bounded_sequence b x))
    (((tendsto_dist_lift x ⟨fun _ => 0, 0, by simp⟩).const_mul _).congr fun i => ?_)
  show |(a:ℝ) - b| * (|s i| * dist (x.val i) 0) = |s i| * dist (a • x.val i) (b • x.val i)
  rw [MetricCone.measure_lower_bound]
  ring
end pointed_metric_ultralimit
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, MetricCone (X i)]
    (s : I → ℝ) : MetricCone (pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) where
  zero := pointed_metric_ultralimit.exists_bounded_local_ideal_expansion
  smul := pointed_metric_ultralimit.smul
  one_smul := pointed_metric_ultralimit.ultralimit_one_smul
  mul_smul := pointed_metric_ultralimit.ultralimit_mul_smul
  zero_smul' := pointed_metric_ultralimit.zero_smul'
  dist_smul_smul_1 := pointed_metric_ultralimit.dist_smul_smul_1
  measure_lower_bound := pointed_metric_ultralimit.dist_smul_same_point
namespace pointed_metric_ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricCone (X i)] {s : I → ℝ}
open MetricCone
theorem ultralimit_mk_action (a : ℝ≥0) (x : BoundedScaledSequence 𝒰 X (fun _ => 0) s) : a • mk x = mk (scale_bounded_sequence a x) := rfl
theorem zero_eq_mk_zero : (0 : pointed_metric_ultralimit 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_scaled_values_of_submodule_limit (x : BoundedScaledSequence 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * isi_100 (x.val i)) 𝒰 (𝓝 (isi_100 (mk x))) := by
  simp only [isi_100]
  rw [zero_eq_mk_zero]
  exact tendsto_dist_lift x _
theorem tendsto_bilinear_form_1 (x y : BoundedScaledSequence 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * matrix_family_bilinear_form (x.val i) (y.val i)) 𝒰 (𝓝 (matrix_family_bilinear_form (mk x) (mk y))) := by
  have h := ((((tendsto_scaled_values_of_submodule_limit x).pow 2).add ((tendsto_scaled_values_of_submodule_limit y).pow 2)).sub
    ((tendsto_dist_lift x y).pow 2)).div_const 2
  refine h.congr fun i => ?_
  simp only [matrix_family_bilinear_form, mul_pow, sq_abs]
  ring
theorem exists_representative_of_quotient_sum [∀ i, Had_100 (X i)] (x y : BoundedScaledSequence 𝒰 X (fun _ => 0) s) :
    ∃ z : BoundedScaledSequence 𝒰 X (fun _ => 0) s,
      (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨m, hm⟩ := product_geodesic_apply x y ht
  refine ⟨scale_bounded_sequence 2 m, fun i => ?_, ?_⟩
  · show (2 : ℝ≥0) • m.val i = (2 : ℝ≥0) • Had_100.exists_iterate_stable_prime_subset (x.val i) (y.val i) (1 / 2)
    rw [hm]
  · show (2 : ℝ≥0) • Had_100.exists_iterate_stable_prime_subset (mk x) (mk y) (1 / 2) = mk (scale_bounded_sequence 2 m)
    rw [geodesic_mk_eq x y m ht hm]
    rfl
end pointed_metric_ultralimit

end Ari_102
