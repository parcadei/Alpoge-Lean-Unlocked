module
public import P.IndexedPresentationOfDistLe_M59369
public import P.ProjectiveScalarExtension_M37276
public import P.EventuallyFiltrationDistLe_M15416

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

def residue_subgroup_weight (G : Subgroup residue_coordinate_space) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : scalar_extension_condition_1 p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • ((g : residue_coordinate_space) • z)) w

def subgroup_residue_weight (I₀ : Finset prime_measure_index) (G : Subgroup residue_coordinate_space) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : scalar_extension_condition_1 p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • (u ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) w

variable {I₀ : Finset prime_measure_index} {G : Subgroup residue_coordinate_space} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : scalar_extension_condition_1 p W.M}

theorem residue_subgroup_measure_condition : real_function_measure_condition (residue_subgroup_weight G s t w) := by
  intro x y τ hτ
  unfold residue_subgroup_weight
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := TranscendentalParameter.depth_weight_measure_condition w (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • ((g : residue_coordinate_space) • x)) (t • ((g : residue_coordinate_space) • y)) τ hτ
  rw [Had_100.stable_subset_smul (g : residue_coordinate_space) x y hτ, MetricCone.stable_subset_smul t _ _ hτ]
  exact hc

theorem residue_subgroup_weight_invariant {g : residue_coordinate_space} (hg : g ∈ G) (z : W.M.F) : residue_subgroup_weight G s t w (g • z) = residue_subgroup_weight G s t w z := by
  unfold residue_subgroup_weight
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem residue_subgroup_weight_sub_le (z z' : W.M.F) :
    residue_subgroup_weight G s t w z - residue_subgroup_weight G s t w z' ≤ t * isi_100 w * dist z z' := by
  unfold residue_subgroup_weight
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * isi_100 w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := TranscendentalParameter.weight_sub_le_dist_mul_sqrt w (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • ((g : residue_coordinate_space) • z)) (t • ((g : residue_coordinate_space) • z'))
        rw [MetricCone.dist_smul_smul, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * isi_100 w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem subgroup_weight_le_average (z : W.M.F) : residue_subgroup_weight G s t w z ≤ residue_subgroup_weight G s t w (Lift.subgroup_average G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : residue_coordinate_space)⟩
  have hlip : LipschitzWith (t * (isi_100 w).toNNReal) (residue_subgroup_weight G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := residue_subgroup_weight_sub_le (G := G) (s := s) (t := t) (w := w) a b
    have h2 := residue_subgroup_weight_sub_le (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (MetricCone.matrix_norm_nonneg w)]
    exact ⟨h1, h2⟩
  have hK : NonemptyClosedConvexSet {y : W.M.F | residue_subgroup_weight G s t w z ≤ residue_subgroup_weight G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show residue_subgroup_weight G s t w z ≤ residue_subgroup_weight G s t w z from le_rfl⟩⟩
    have hc := residue_subgroup_measure_condition (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show residue_subgroup_weight G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := Had_100.weighted_barycenter_mem Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show residue_subgroup_weight G s t w z ≤ residue_subgroup_weight G s t w ((g : residue_coordinate_space) • z)
      rw [residue_subgroup_weight_invariant g.2]
  rw [Had_100.orbit_average_eq_projection] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem residue_weight_dist_bound (θ : ℝ≥0) (u u' : W.M.F) :
    subgroup_residue_weight I₀ G s t w θ u - subgroup_residue_weight I₀ G s t w θ u' ≤ t * isi_100 w * dist u u' := by
  unfold subgroup_residue_weight
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * isi_100 w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)
        have h := TranscendentalParameter.weight_sub_le_dist_mul_sqrt w (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [MetricCone.dist_smul_smul] at h
        have h2 := MetricCone.dist_translate_scaled_sum u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * isi_100 w := h
          _ ≤ (t : ℝ) * dist u u' * isi_100 w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (MetricCone.matrix_norm_nonneg w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem subgroup_residue_weight_eq_translate (hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u : W.M.F} (hu : bou_100 (fin_110 I₀) u) (θ : ℝ≥0) :
    subgroup_residue_weight I₀ G s t w θ u = residue_subgroup_weight G s t w (u ⊞₂ θ • finite_coordinate_element W I₀) := by
  unfold subgroup_residue_weight residue_subgroup_weight
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [fixed_add_smul_equivariant (hG g g.2) hu θ]

end com_125
