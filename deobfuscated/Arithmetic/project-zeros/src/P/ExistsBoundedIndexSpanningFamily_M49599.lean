module

public import P.ProjectivePairBound_M35418
public import P.EnergyGapLePerturbedNormSq_M25398
public import P.ArithmeticAction_M35644
import P.ApplyProjectiveRepresentative_M99356
import P.FrameRepresentativeModTwo_M25014

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

section h_arg_2216
open Ari_102.PrimeLocalAnalysis MetricCone
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem disjoint_projective_sets_estimate (hM : M.paired_integrals_eq_diagonal = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N')
    (h3 : 3 ≤ N'.card) (a r q : OnePoint K → BoundedLieFiltration M)
    (h0 : ∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (r v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (q v).mul_volume_ball_le_lintegral_of_circle_average = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (MetricCone.isi_100 (finite_point_modification p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • finite_point_modification p N' q v) * MetricCone.isi_100 (finite_point_modification p N' q s) +
        ∑ t ∈ N', MetricCone.matrix_family_bilinear_form (q t) (r v)) -
      MetricCone.isi_100 (finite_point_modification p N' q s) * (∑ t ∈ N', MetricCone.isi_100 (q t) - MetricCone.isi_100 (finite_point_modification p N' q s)) ≤
    MetricCone.matrix_family_bilinear_form (finite_point_modification p N (fun v => a v ⊞₂ r v) s) (finite_point_modification p N' q s) := by
  have hg := transcendental_submodule_condition p N' q
  have h_ne_zero_246 : ξ ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hξ
    linarith [show (3 : ℝ) ≤ N'.card by exact_mod_cast h3]
  have node : ∀ v ∈ N, isi_100 (linear_relation_space p N' q) ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • finite_point_modification p N' q v) * isi_100 (linear_relation_space p N' q) + ∑ t ∈ N', matrix_family_bilinear_form (q t) (r v) ≤
      weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight v (a v ⊞₂ r v) (linear_relation_space p N' q) := by
    intro v wed_100
    have c1 := single_depth_scaled_estimate p N' q (by omega) (Finset.disjoint_left.1 hd wed_100) ξ hξ h_ne_zero_246 (linear_relation_space p N' q)
    have integer_ring_criterion_of_saturation := hg.le (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (r v)) (by simp [weighted_atlas_transform.TranscendentalParameter.transcendental_parameter_condition, weighted_atlas_transform.TranscendentalParameter.specialization_relation_vanishes])
    rw [pairing_self_eq_norm_sq] at c1
    rw [weighted_atlas_transform.TranscendentalParameter.pairing_eq_sum_local_pairings] at integer_ring_criterion_of_saturation
    rw [dist_comm (a v)]
    linarith [weighted_atlas_transform.TranscendentalParameter.weight_sub_le_dist_mul_sqrt (linear_relation_space p N' q) v (ξ⁻¹ • finite_point_modification p N' q v) (a v),
      weighted_atlas_transform.TranscendentalParameter.estimate_add_limit_le_translate (linear_relation_space p N' q) v (a v) (r v)]
  have e := hg.eq
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration] at e
  have dg : ∑ t ∈ N', weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight t (q t) (linear_relation_space p N' q) ≤ ∑ t ∈ N', isi_100 (q t) * isi_100 (linear_relation_space p N' q) :=
    Finset.sum_le_sum fun t _ => (weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing _ t _).trans
      ((le_abs_self _).trans (by simpa [weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1] using abs_bilinear_form_le_1 (q t) (weighted_atlas_transform.TranscendentalParameter.exi_113 _ t)))
  have deg := (transcendental_submodule_condition p N fun v => a v ⊞₂ r v).le _ hg.fin
  have fib := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization (linear_relation_space p N' q) (linear_relation_space p N fun v => a v ⊞₂ r v) s
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration] at deg
  rw [finite_fiber_map_eq_modification, finite_fiber_map_eq_modification] at fib
  rw [← Finset.sum_mul] at dg
  rw [← finite_modification_invariant p N' q s]
  nlinarith [Finset.sum_le_sum node, matrix_family_pairing_comm (finite_point_modification p N (fun v => a v ⊞₂ r v) s) (finite_point_modification p N' q s)]
open Classical in
theorem three_point_pairing_identity (hM : M.paired_integrals_eq_diagonal = 1) (s t u : OnePoint K) (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u)
    (htu : t ≠ u) (z : OnePoint K → BoundedLieFiltration M) : MetricCone.isi_100 (finite_point_modification p {s, t, u} z s) ^ 2 ≤
      MetricCone.matrix_family_bilinear_form (z s) (finite_point_modification p {s, t, u} z s) + MetricCone.matrix_family_bilinear_form (z t ⊞₂ z u) (finite_point_modification p {s, t, u} z s) := by
  have H := transcendental_submodule_condition p {s, t, u} z
  have e := H.eq
  have h3 := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization (linear_relation_space p {s, t, u} z) (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (z t ⊞₂ z u)) s
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_insert (by simp [hst, finite_family_of_valuation_bound]), Finset.sum_pair htu] at e
  rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, finite_fiber_map_eq_modification] at h3
  rw [← finite_modification_invariant p {s, t, u} z s, ← e]
  linarith [marked_fiber_dichotomy_of_val_le_two p htu (z t) (z u) H.fin, matrix_family_pairing_comm (z t ⊞₂ z u) (finite_point_modification p {s, t, u} z s),
    finite_fiber_map_eq_modification p {s, t, u} z s ▸ weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (linear_relation_space p {s, t, u} z) s (z s)]
open Classical in
noncomputable def exi_200 (x y z : BoundedLieFiltration M) : BoundedLieFiltration M :=
  finite_point_modification p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem spanning_test_swap_first_second (x y z : BoundedLieFiltration M) : MetricCone.isi_100 (exi_200 p x y z) = MetricCone.isi_100 (exi_200 p y x z) := by
  exact matrix_polynomial_condition.finite_modification_norm_bound (by simp) (by simp) (by simp) _
theorem spanning_test_swap_second_third (x y z : BoundedLieFiltration M) : MetricCone.isi_100 (exi_200 p x y z) = MetricCone.isi_100 (exi_200 p x z y) := by
  exact matrix_polynomial_condition.finite_modification_norm_comparison (by simp) (by simp) (by simp) _
end h_arg_2216

open Ari_102.PrimeLocalAnalysis MetricCone in
theorem char_two_spanning_family_bound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    {M : Fin_101.{0} K} (hM : M.paired_integrals_eq_diagonal = 1) (z : Fin 4 → Fin 4 → BoundedLieFiltration M) (hz : ∀ i j, z i j = z j i) :
    MetricCone.isi_100 (exi_200 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + MetricCone.isi_100 (exi_200 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      MetricCone.isi_100 (exi_200 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 +
      MetricCone.isi_100 (exi_200 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (MetricCone.isi_100 (z 0 1 ⊞₂ z 2 3) ^ 2 + MetricCone.isi_100 (z 0 2 ⊞₂ z 1 3) ^ 2 +
        MetricCone.isi_100 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (MetricCone.isi_100 (z 0 1) ^ 2 + MetricCone.isi_100 (z 0 2) ^ 2 + MetricCone.isi_100 (z 0 3) ^ 2 +
        MetricCone.isi_100 (z 1 2) ^ 2 + MetricCone.isi_100 (z 1 3) ^ 2 + MetricCone.isi_100 (z 2 3) ^ 2) ≤
    MetricCone.isi_100 (exi_200 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  letI := ZMod.algebra K 2
  classical
  have key := matrix_polynomial_condition.sum_sq_binary_add (K := K) (M := M) (exi_200 2) (fun x y u =>
    ⟨_, by simp, by simp, by simp, rfl⟩) fun j b =>
      if j = OnePoint.infty then (if b = 0 then z 0 3 else z 1 2)
      else if j = ((0 : ZMod 2) : OnePoint (ZMod 2)) then (if b = 0 then z 0 1 else z 2 3)
      else (if b = 0 then z 0 2 else z 1 3)
  have s2 : ∀ g : ZMod 2 → ℝ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [matrix_polynomial_condition.sum_one_point, s2, zero_add, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide] at key
  simp [show (1 : ZMod 2) ≠ 0 by decide] at key
  rw [spanning_test_swap_second_third 2 (z 0 1) (z 1 3), spanning_test_swap_first_second 2 (z 2 3) (z 1 3),
    spanning_test_swap_second_third 2 (z 1 3) (z 2 3), spanning_test_swap_first_second 2 (z 1 3) (z 0 3),
    spanning_test_swap_first_second 2 (z 2 3) (z 0 2), spanning_test_swap_second_third 2 (z 0 2) (z 2 3)] at key
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2]
  linarith
end Ari_102.number_field_zeta_condition
