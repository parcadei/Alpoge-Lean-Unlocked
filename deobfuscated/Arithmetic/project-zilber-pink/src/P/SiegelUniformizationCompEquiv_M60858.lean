module

public import P.ExistsChartForParameterFiber_M92508

import P.MatrixFamilyPairingComm_M50574
import P.FinsetSumCharacterCongr_M94857
import P.FinsetSumCharacterCongr_M81169

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (uniformizations_equivalent)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeAverages
export _root_.Ari_102.PrimeLocalAnalysis.PrimeAverages (pairing_add_of_indep)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeAverages
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (disjoint_average_norm_dist_bounds finset_sum_character_congr_1 sum_character_empty weighted_pairing projected_distance_le_dist matrix_weight_nonneg)
export _root_.Ari_102.PrimeLocalAnalysis (weighted_dist_triangle additive_pairing_cone_pair squared_average_norm_le)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type}

theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := Ari_102.PrimeLocalAnalysis.sum_character_empty u

theorem finset_sum_character_congr_1 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v :=
  Ari_102.PrimeLocalAnalysis.finset_sum_character_congr_1 h

theorem box_cone_of_additive_pairing {𝒦 : Set X} (h : AdditivePairingCone 𝒦) : BoxCone 𝒦 := h.box_cone_generated

theorem partial_add_interchange {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.partial_add_interchange ha hb hc hd

theorem pair_finset_sum {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v = prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i :=
  (h.pair_finset_sum hu wed_100).symm

theorem local_submodule_congr_eventually_eq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : disjoint_average_norm_dist_bounds u N = disjoint_average_norm_dist_bounds v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (disjoint_average_norm_dist_bounds x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (disjoint_average_norm_dist_bounds x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    Had_100.barycenter_variance_le _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (disjoint_average_norm_dist_bounds v N); have := s v (disjoint_average_norm_dist_bounds u N); rw [e, e] at *
  have := dist_comm (disjoint_average_norm_dist_bounds u N) (disjoint_average_norm_dist_bounds v N); have := @dist_nonneg _ _ (disjoint_average_norm_dist_bounds u N) (disjoint_average_norm_dist_bounds v N)
  exact dist_le_zero.1 (by nlinarith)

theorem eq_of_sq_le_of_pairing_le {x y : X} (h : isi_100 x ≤ isi_100 y) (h' : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y :=
  ContinuousWeights.eq_of_sq_le_of_pairing_le (by nlinarith [pow_le_pow_left₀ (matrix_norm_nonneg x) h 2])

end Cone

section Mri_100

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem sum_pair_eq_binary_sum {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    prime_power_fiber_scaling_finset_sum {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold prime_power_fiber_scaling_finset_sum; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_eq_top]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact binary_sum_comm _ _

theorem sum_eq_pair_add_sum_erase (u : Fin 2 → M.F) : prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact sum_pair_eq_binary_sum (by decide) u

theorem pairing_smul_add (x y : M.F) (c : ℝ≥0) : matrix_family_bilinear_form x (c • x ⊞₂ y) = c * isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  rw [(additive_pairing_cone_pair x y).add (c • x) ⟨c, 0, by simp [box_zero_eq_top]⟩ y ⟨0, 1, by simp [binary_sum_comm, box_zero_eq_top]⟩
    x ⟨1, 0, by simp [box_zero_eq_top]⟩, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq]

theorem exists_uniform_filtration_bound {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (disjoint_average_norm_dist_bounds x) atTop (𝓝 x₀))
    (hy : Tendsto (disjoint_average_norm_dist_bounds y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ h_loc_24292 h_arg_11958, Mri_100.compatible_ring_filtrations h_loc_24292 h_arg_11958 ∧ (∀ i ≤ N, Mri_100.weighted_witt_matrix_condition h_loc_24292 h_arg_11958 (y i) ∧ SquareCornerBounds h_loc_24292 (x i) (y i)) ∧
      weighted_pairing Ξ x₀ y₀ ≤ weighted_pairing h_loc_24292 x₀ y₀) : isi_100 x₀ ^ 2 + weighted_pairing Ξ x₀ y₀ ^ 2 ≤ isi_100 y₀ ^ 2 := by
  have key : ∀ N, isi_100 (disjoint_average_norm_dist_bounds x N) ^ 2 +
      max (weighted_pairing Ξ x₀ y₀ - dist x₀ (disjoint_average_norm_dist_bounds x N) - dist (disjoint_average_norm_dist_bounds y N) y₀) 0 ^ 2 ≤ isi_100 (disjoint_average_norm_dist_bounds y N) ^ 2 :=
      fun N => by
    obtain ⟨h_loc_24292, h_arg_11958, ho, hk, hle⟩ := h N
    have b := squared_average_norm_le ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, disjoint_average_norm_dist_bounds (fun i => z (min i N)) N = disjoint_average_norm_dist_bounds z N := fun z =>
      local_submodule_congr_eventually_eq fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (weighted_pairing Ξ x₀ y₀ - dist x₀ (disjoint_average_norm_dist_bounds x N) - dist (disjoint_average_norm_dist_bounds y N) y₀) 0 ≤
        weighted_pairing h_loc_24292 (disjoint_average_norm_dist_bounds x N) (disjoint_average_norm_dist_bounds y N) := max_le (by
          linarith [weighted_dist_triangle h_loc_24292 x₀ (disjoint_average_norm_dist_bounds x N) y₀, weighted_dist_triangle h_loc_24292 (disjoint_average_norm_dist_bounds x N) (disjoint_average_norm_dist_bounds y N) y₀,
            projected_distance_le_dist h_loc_24292 x₀ (disjoint_average_norm_dist_bounds x N), projected_distance_le_dist h_loc_24292 (disjoint_average_norm_dist_bounds y N) y₀]) (matrix_weight_nonneg _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (matrix_weight_nonneg Ξ x₀ y₀)] at this

end Mri_100

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem exists_disjoint_reindexing {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' :=
  conj' h.1 h'.1 (FiniteMeasureModels.uniformizations_equivalent h h')

theorem siegel_uniformization_comp_equiv {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (e : Γ ≃ Δ) : siegel_uniformization_1 (e ∘ E) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h e

theorem indep_of_joint_uniformization {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : Indep E E' :=
  (uniform_pair_iff.1 h).2.2

theorem siegel_uniformization_fst_of_prod_1 {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E := (uniform_pair_iff.1 h).1

theorem uniformization_right {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E' :=
  (uniform_pair_iff.1 h).2.1

theorem finite_group_coordinate_comparison {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 (exi_114 E' E) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.prodComm Γ Δ)

theorem uniformization_add_left [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 E fun ω => E ω + E' ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem siegel_uniformization_sum_transfer [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 E' fun ω => E ω + E' ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem indep_coordinate_complement {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → Γ}
    (h : siegel_uniformization_1 fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : NormalizedMeasureAction K}

theorem weighted_pairing_invariant (g : residue_coordinate_space) (Ξ x y : W.M.F) : weighted_pairing (g • Ξ) (g • x) (g • y) = weighted_pairing Ξ x y := by
  simp only [weighted_pairing, NormalizedMeasureAction.smul_eq_left_mul_matrix]
  congr 1; funext t
  rw [← W.permutation_smul, ← W.action_map_add, ← W.action_map_add, (W.isometry_configuration_permutation g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem bilinear_form_sum_eq_right {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x)
    (hx : bou_100 Z x) (hy : bou_100 Z' y) (hu : bou_100 Z' u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u :=
  PrimeAverages.pairing_add_of_indep h hN hx hy hu

theorem weighted_pairing_independent_sum {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z' Z) {Ξ h_arg_3910 x y : W.M.F} (hN : mem_polar_cone_1 h_arg_3910)
    (h_loc_5954 : bou_100 Z' h_arg_3910) (h_loc_23822 : bou_100 Z Ξ) (hx : bou_100 Z x) (hy : bou_100 Z y) :
    weighted_pairing (Ξ ⊞₂ h_arg_3910) x y = weighted_pairing Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1
  have ht : bou_100 Z (t • Ξ) := c.smul t Ξ h_loc_23822
  have ht' : bou_100 Z' (t • h_arg_3910) := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z').1.smul t h_arg_3910 h_loc_5954
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, bou_100 Z z → z ⊞₂ t • (Ξ ⊞₂ h_arg_3910) = t • h_arg_3910 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_metric_cone_box, binary_sum_comm z, binary_sum_comm (t • Ξ) (t • h_arg_3910), ← (indep_dist_and_assoc h hN' ht' ht hz).2,
      binary_sum_comm (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (indep_dist_and_assoc h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
