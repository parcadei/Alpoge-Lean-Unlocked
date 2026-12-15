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
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem disjoint_projective_sets_estimate (hM : M.paired_integrals_eq_diagonal = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → BoundedLieFiltration M) (h0 : ∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (r v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (q v).mul_volume_ball_le_lintegral_of_circle_average = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (MetricCone.isi_100 (finite_point_modification p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • finite_point_modification p N' q v) * MetricCone.isi_100 (finite_point_modification p N' q s) +
        ∑ t ∈ N', MetricCone.matrix_family_bilinear_form (q t) (r v)) -
      MetricCone.isi_100 (finite_point_modification p N' q s) * (∑ t ∈ N', MetricCone.isi_100 (q t) - MetricCone.isi_100 (finite_point_modification p N' q s)) ≤
    MetricCone.matrix_family_bilinear_form (finite_point_modification p N (fun v => a v ⊞₂ r v) s) (finite_point_modification p N' q s) := by
  have hg := transcendental_submodule_condition p N' q
  have hh := transcendental_submodule_condition p N fun v => a v ⊞₂ r v
  have h_loc_24669 : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have h_ne_zero_246 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization (linear_relation_space p N' q) (linear_relation_space p N fun v => a v ⊞₂ r v) s
  rw [finite_fiber_map_eq_modification, finite_fiber_map_eq_modification] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [MetricCone X] (x y : X), MetricCone.matrix_family_bilinear_form x y = MetricCone.matrix_family_bilinear_form y x := fun x y => by
    unfold MetricCone.matrix_family_bilinear_form; rw [dist_comm]; ring
  have self : ∀ x : scalar_extension_condition_1 p M, MetricCone.matrix_family_bilinear_form x x = MetricCone.isi_100 x ^ 2 := fun x => by unfold MetricCone.matrix_family_bilinear_form; simp
  rw [← finite_modification_invariant]
  have con_105 : (linear_relation_space p N' q).coefficient_bound_of_algebraic_independence ≤ MetricCone.isi_100 (linear_relation_space p N' q) * (∑ t ∈ N', MetricCone.isi_100 (q t) - MetricCone.isi_100 (linear_relation_space p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight t (q t) (linear_relation_space p N' q) ≤ ∑ t ∈ N', MetricCone.isi_100 (linear_relation_space p N' q) * MetricCone.isi_100 (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := weighted_atlas_transform.TranscendentalParameter.weight_sub_le_dist_mul_sqrt (linear_relation_space p N' q) t (q t) 0
        rw [weighted_atlas_transform.TranscendentalParameter.estimate_zero] at this
        unfold MetricCone.isi_100 at *
        linarith
    unfold weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have wed_100 : ∀ v ∈ N, MetricCone.isi_100 (linear_relation_space p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • finite_point_modification p N' q v) * MetricCone.isi_100 (linear_relation_space p N' q) +
      ∑ t ∈ N', MetricCone.matrix_family_bilinear_form (q t) (r v) ≤ weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight v (a v ⊞₂ r v) (linear_relation_space p N' q) := fun v wed_100 => by
    have c₁ := single_depth_scaled_estimate p N' q (by omega) (Finset.disjoint_left.1 hd wed_100) ξ hξ h_ne_zero_246 (linear_relation_space p N' q)
    have c₂ := weighted_atlas_transform.TranscendentalParameter.weight_sub_le_dist_mul_sqrt (linear_relation_space p N' q) v (ξ⁻¹ • finite_point_modification p N' q v) (a v)
    have c₃ := weighted_atlas_transform.TranscendentalParameter.estimate_add_limit_le_translate (linear_relation_space p N' q) v (a v) (r v)
    have c₄ := hg.le (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (r v)) (by unfold weighted_atlas_transform.TranscendentalParameter.transcendental_parameter_condition; rw [weighted_atlas_transform.TranscendentalParameter.specialization_relation_vanishes]; simp)
    rw [weighted_atlas_transform.TranscendentalParameter.pairing_eq_sum_local_pairings] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum wed_100
  unfold weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration at h₁
  rw [comm (finite_point_modification p N _ s)]
  linarith

open Classical in
theorem three_point_pairing_identity (hM : M.paired_integrals_eq_diagonal = 1) (s t u : OnePoint K) (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → BoundedLieFiltration M) : MetricCone.isi_100 (finite_point_modification p {s, t, u} z s) ^ 2 ≤
      MetricCone.matrix_family_bilinear_form (z s) (finite_point_modification p {s, t, u} z s) + MetricCone.matrix_family_bilinear_form (z t ⊞₂ z u) (finite_point_modification p {s, t, u} z s) := by
  have hh := transcendental_submodule_condition p {s, t, u} z
  have e := hh.eq
  unfold weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration at e
  rw [Finset.sum_insert (by simp [hst, finite_family_of_valuation_bound]), Finset.sum_pair htu] at e
  have h₁ := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (linear_relation_space p {s, t, u} z) s (z s)
  have h₂ := marked_fiber_dichotomy_of_val_le_two p htu (z t) (z u) hh.fin
  have h₃ := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization (linear_relation_space p {s, t, u} z) (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (z t ⊞₂ z u)) s
  rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, finite_fiber_map_eq_modification] at h₃
  rw [finite_fiber_map_eq_modification] at h₁
  have comm : MetricCone.matrix_family_bilinear_form (finite_point_modification p {s, t, u} z s) (z t ⊞₂ z u) = MetricCone.matrix_family_bilinear_form (z t ⊞₂ z u) (finite_point_modification p {s, t, u} z s) := by
    unfold MetricCone.matrix_family_bilinear_form; rw [dist_comm]; ring
  rw [← finite_modification_invariant]
  linarith

open Classical in
noncomputable def exi_200 (x y z : BoundedLieFiltration M) : BoundedLieFiltration M :=
  finite_point_modification p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem spanning_test_swap_first_second (x y z : BoundedLieFiltration M) : MetricCone.isi_100 (exi_200 p x y z) = MetricCone.isi_100 (exi_200 p y x z) :=
  matrix_polynomial_condition.finite_modification_norm_bound (by simp) (by simp) (by simp) _
theorem spanning_test_swap_second_third (x y z : BoundedLieFiltration M) : MetricCone.isi_100 (exi_200 p x y z) = MetricCone.isi_100 (exi_200 p x z y) :=
  matrix_polynomial_condition.finite_modification_norm_comparison (by simp) (by simp) (by simp) _
end h_arg_2216

open Ari_102.PrimeLocalAnalysis MetricCone in
theorem char_two_spanning_family_bound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : Fin_101.{0} K} (hM : M.paired_integrals_eq_diagonal = 1)
    (z : Fin 4 → Fin 4 → BoundedLieFiltration M) (hz : ∀ i j, z i j = z j i) :
    MetricCone.isi_100 (exi_200 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + MetricCone.isi_100 (exi_200 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      MetricCone.isi_100 (exi_200 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + MetricCone.isi_100 (exi_200 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (MetricCone.isi_100 (z 0 1 ⊞₂ z 2 3) ^ 2 + MetricCone.isi_100 (z 0 2 ⊞₂ z 1 3) ^ 2 + MetricCone.isi_100 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (MetricCone.isi_100 (z 0 1) ^ 2 + MetricCone.isi_100 (z 0 2) ^ 2 + MetricCone.isi_100 (z 0 3) ^ 2 + MetricCone.isi_100 (z 1 2) ^ 2 +
        MetricCone.isi_100 (z 1 3) ^ 2 + MetricCone.isi_100 (z 2 3) ^ 2) ≤
    MetricCone.isi_100 (exi_200 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → BoundedLieFiltration M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := matrix_polynomial_condition.sum_sq_binary_add (exi_200 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [matrix_polynomial_condition.sum_one_point, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, spanning_test_swap_second_third 2 (z 0 1) (z 1 2), spanning_test_swap_second_third 2 (z 0 2),
    spanning_test_swap_first_second 2 (z 0 2) (z 2 3), spanning_test_swap_first_second 2 (z 0 3), spanning_test_swap_second_third 2 (z 1 3), spanning_test_swap_first_second 2 (z 1 3)]
  linarith

end Ari_102.number_field_zeta_condition
