module

public import P.ExistsChartForParameterFiber_M82390

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteAverages
open MetricCone Had_100

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type}

theorem sum_character_empty (u : σ → X) : prime_power_fiber_scaling_finset_sum ∅ u = 0 := by simp [prime_power_fiber_scaling_finset_sum]
theorem finset_sum_character_congr_1 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem box_cone_of_additive_pairing {𝒦 : Set X} (h : AdditivePairingCone 𝒦) : BoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem partial_add_interchange {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.indep_pair_reassoc ha hb (h.box _ hc _ hd), h.indep_pair_reassoc ha hc (h.box _ hb _ hd), ← h.indep_pair_reassoc hb hc hd, ← h.indep_pair_reassoc hc hb hd,
    binary_sum_comm b c]
theorem pair_finset_sum {𝒦 : Set X} (h : AdditivePairingCone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (wed_100 : ∀ i ∈ s, v i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s v = prime_power_fiber_scaling_finset_sum s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_character_empty]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => wed_100 i (Finset.mem_insert_of_mem hi)
    rw [uniformized_polar_family_bound h ha hu, uniformized_polar_family_bound h ha wed_100, uniformized_polar_family_bound h ha fun i hi => h.box _ (hu i hi) _ (wed_100 i hi),
      ← ih hu' hv']
    exact partial_add_interchange h (hu a (Finset.mem_insert_self a s)) ((box_cone_of_additive_pairing h).prime_power_fiber_scaling_finset_sum hu')
      (wed_100 a (Finset.mem_insert_self a s)) ((box_cone_of_additive_pairing h).prime_power_fiber_scaling_finset_sum hv')
theorem local_submodule_congr_eventually_eq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : disjoint_average_norm_dist_bounds u N = disjoint_average_norm_dist_bounds v N := by
  refine dist_le_zero.1 (((average_pairing_and_variance u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem eq_of_sq_le_of_pairing_le {x y : X} (h : isi_100 x ≤ isi_100 y) (h' : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y := by
  simpa using add_of_eventual_residue_model (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section Mri_100
variable {K : Type} [Field K] {M : Fin_101.{0} K}
theorem sum_pair_eq_binary_sum {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    prime_power_fiber_scaling_finset_sum {a, b} u = u a ⊞₂ u b := by
  have flat := additive_pairing_cone_pair (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [uniformized_polar_family_bound flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [prime_power_fiber_scaling_finset_sum]
theorem sum_eq_pair_add_sum_erase (u : Fin 2 → M.F) : prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 :=
  sum_pair_eq_binary_sum (a := 0) (b := 1) (by decide) u
theorem pairing_smul_add (x y : M.F) (c : ℝ≥0) : matrix_family_bilinear_form x (c • x ⊞₂ y) = c * isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  rw [(additive_pairing_cone_pair x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq]

theorem exists_uniform_filtration_bound {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (disjoint_average_norm_dist_bounds x) atTop (𝓝 x₀))
    (hy : Tendsto (disjoint_average_norm_dist_bounds y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ h_loc_24292 h_arg_11958, Mri_100.compatible_ring_filtrations h_loc_24292 h_arg_11958 ∧ (∀ i ≤ N, Mri_100.weighted_witt_matrix_condition h_loc_24292 h_arg_11958 (y i) ∧ SquareCornerBounds h_loc_24292 (x i) (y i)) ∧
      weighted_pairing Ξ x₀ y₀ ≤ weighted_pairing h_loc_24292 x₀ y₀) : isi_100 x₀ ^ 2 + weighted_pairing Ξ x₀ y₀ ^ 2 ≤ isi_100 y₀ ^ 2 := by
  have integrality_test_coeff_eq : Continuous (isi_100 : M.F → ℝ) := by unfold isi_100; fun_prop
  have step : ∀ N, isi_100 (disjoint_average_norm_dist_bounds x N) ^ 2 + (max (weighted_pairing Ξ x₀ y₀ - dist x₀ (disjoint_average_norm_dist_bounds x N) - dist (disjoint_average_norm_dist_bounds y N) y₀) 0) ^ 2 ≤
      isi_100 (disjoint_average_norm_dist_bounds y N) ^ 2 := fun N => by
    obtain ⟨h_loc_24292, h_arg_11958, adj_100, mab_100, le⟩ := h N
    have d3 := squared_average_norm_le adj_100 (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (mab_100 _ (min_le_right i N)).1) (fun i => (mab_100 _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, disjoint_average_norm_dist_bounds (fun i => z (min i N)) N = disjoint_average_norm_dist_bounds z N := fun z =>
      local_submodule_congr_eventually_eq fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := weighted_dist_triangle h_loc_24292 x₀ (disjoint_average_norm_dist_bounds x N) y₀
    have t₂ := weighted_dist_triangle h_loc_24292 (disjoint_average_norm_dist_bounds x N) (disjoint_average_norm_dist_bounds y N) y₀
    have l₁ := projected_distance_le_dist h_loc_24292 x₀ (disjoint_average_norm_dist_bounds x N)
    have l₂ := projected_distance_le_dist h_loc_24292 (disjoint_average_norm_dist_bounds y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact matrix_weight_nonneg _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((integrality_test_coeff_eq.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((integrality_test_coeff_eq.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (matrix_weight_nonneg _ _ _)] at lim
end Mri_100

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem exists_disjoint_reindexing {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem siegel_uniformization_comp_equiv {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (e : Γ ≃ Δ) : siegel_uniformization_1 (e ∘ E) := h.comp (uniform_fibers_of_equiv e)
theorem indep_of_joint_uniformization {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : Indep E E' := (uniform_pair_iff.1 h).2.2
theorem siegel_uniformization_fst_of_prod_1 {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E := (uniform_pair_iff.1 h).1
theorem uniformization_right {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 E' := (uniform_pair_iff.1 h).2.1
theorem finite_group_coordinate_comparison {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 (exi_114 E' E) :=
  siegel_uniformization_comp_equiv h (Equiv.prodComm _ _)
theorem uniformization_add_left [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 E fun ω => E ω + E' ω) := siegel_uniformization_comp_equiv h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem siegel_uniformization_sum_transfer [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using uniformization_add_left (finite_group_coordinate_comparison h)
theorem indep_coordinate_complement {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → Γ} (h : siegel_uniformization_1 fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  indep_of_joint_uniformization (siegel_uniformization_comp_equiv h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
theorem weighted_pairing_invariant (g : residue_coordinate_space) (Ξ x y : W.M.F) : weighted_pairing (g • Ξ) (g • x) (g • y) = weighted_pairing Ξ x y := by
  simp only [weighted_pairing, ← smul_comm g, ← smul_box_add, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem bilinear_form_sum_eq_right {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x)
    (hy : bou_100 Z' y) (hu : bou_100 Z' u) : matrix_family_bilinear_form (x ⊞₂ y) u = matrix_family_bilinear_form y u := by
  simpa using (polar_cone_of_indep h hN (x' := 0) (fun p _ => (bilinear_form_zero_left p).le) (by simpa using hN) hx
    (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hy hu).2.1
theorem weighted_pairing_independent_sum {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z' Z) {Ξ h_arg_3910 x y : W.M.F} (hN : mem_polar_cone_1 h_arg_3910) (h_loc_5954 : bou_100 Z' h_arg_3910)
    (h_loc_23822 : bou_100 Z Ξ) (hx : bou_100 Z x) (hy : bou_100 Z y) : weighted_pairing (Ξ ⊞₂ h_arg_3910) x y = weighted_pairing Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z').1.smul t _ h_loc_5954
  have assoc : ∀ z, bou_100 Z z → z ⊞₂ t • (Ξ ⊞₂ h_arg_3910) = t • h_arg_3910 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_metric_cone_box, binary_sum_comm z (t • Ξ), (indep_dist_and_assoc h hN' fix' (cone.smul t _ h_loc_23822) hz).2, binary_sum_comm z,
      binary_sum_comm (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (indep_dist_and_assoc h hN' fix' (cone.box _ hx _ (cone.smul t _ h_loc_23822)) (cone.box _ hy _ (cone.smul t _ h_loc_23822))).1
end Model

end Ari_102.PrimeLocalAnalysis.FiniteAverages
