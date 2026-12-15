module

public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

import P.FiniteCoordinateStabilizerFinite_M94947

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 FiniteWeights_9

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ Γ' Δ' : Type}

def finite_group_approximation_condition [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (characteristic_locus → Γ) → W.M.F) (Z : characteristic_locus → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, siegel_uniformization_1 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ

def observable_family_close [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (characteristic_locus → Γ) → W.M.F) : Prop :=
  ∀ E E', siegel_uniformization_1 (exi_114 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ

def Le [Fintype Γ] [AddCommGroup Γ] (x y : (characteristic_locus → Γ) → W.M.F) : Prop :=
  ∀ E E', siegel_uniformization_1 (exi_114 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'

structure EquivariantFiltrationAssignment [Fintype Γ] (x : (characteristic_locus → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  preserved_under_nonneg_shift : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (x E)

private theorem bilinear_form_sum_lower_bound (x y x' y' : W.M.F) :
    matrix_family_bilinear_form x x' + matrix_family_bilinear_form x y' + (matrix_family_bilinear_form y x' + matrix_family_bilinear_form y y') ≤ matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := pairing_box_add_of_opposite (x ⊞₂ y) x' y'
  have h2 := pairing_box_add_of_opposite x' x y
  have h3 := pairing_box_add_of_opposite y' x y
  rw [matrix_family_pairing_comm (x ⊞₂ y) x', matrix_family_pairing_comm (x ⊞₂ y) y'] at h1
  linarith [matrix_family_pairing_comm x' x, matrix_family_pairing_comm x' y, matrix_family_pairing_comm y' x, matrix_family_pairing_comm y' y]

private theorem zero_mem_polar_cone_1 : mem_polar_cone_1 (0 : W.M.F) := fun p _ => by simp [matrix_family_bilinear_form, isi_100, dist_comm]

private theorem reindex_eq_of_disjoint {Γ : Type} {Z : characteristic_locus → Γ} {I I' : Finset prime_measure_index} {g : residue_coordinate_space}
    (int_109 : DependsOn Z ↑I) (hg : Renaming (↑g) I') (h_le_57 : Disjoint I I') : prime_power_lift_condition_reindex g Z = Z := by
  funext ω
  refine int_109 fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm characteristic_locus).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp h_le_57 hi⟩).symm

private theorem bounded_projection_pairing {Γ : Type} (Z : characteristic_locus → Γ) (y : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z y) ∧ matrix_family_bilinear_form y
    (filtration_level_condition_bounded_filtration_map Z y) = isi_100 (filtration_level_condition_bounded_filtration_map Z y) ^ 2 ∧ isi_100 y ^ 2 = isi_100 (filtration_level_condition_bounded_filtration_map Z y) ^ 2 + dist y (filtration_level_condition_bounded_filtration_map Z y) ^ 2 :=
  have h := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 y
  ⟨h.1, h.2.1, FiniteWeights_9.projection_pythagoras (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 y⟩

private theorem fixed_points_subgroup_nonempty_closed_convex {Γ : Type} (Z : characteristic_locus → Γ) : Had_100.NonemptyClosedConvexSet {p : W.M.F | bou_100 Z p} :=
  BoxCone.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2

private theorem observable_of_factorization {α β : Type} {X : characteristic_locus → α} {Y : characteristic_locus → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : observable_relation X Y := fun ω ω' e => by rw [h, h, e]

private theorem orthogonal_add_left_comm [W.IsDense] [Fintype Γ] {x y : (characteristic_locus → Γ) → W.M.F}
    (hx : Eqv x) (hy : EquivariantFiltrationAssignment y)
    {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : FiniteWeights_9.IndependentTriple A D Z) {z : W.M.F} (hz : bou_100 Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.indep_pair_reassoc h.indA h.coordinate_derivation_criterion).2
  have hxA := bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx h.siegel_uniformization) (FiniteWeights_9.observable_relation_prime_power_zero_one A Z)
  have h_analytic_18 := bou_100.mono hz (FiniteWeights_9.coordinate_pair_relation A Z)
  have c := fun {u v : W.M.F} (hu : bou_100 (exi_114 A Z) u) (wed_100 : bou_100 (exi_114 A Z) v) =>
    (indep_dist_and_assoc hind (hy.preserved_under_nonneg_shift D h.siegel_uniformization_data) (Eqv.exists_base_coordinates_of_galois_stable_line hy.eqv h.siegel_uniformization_data) hu wed_100).2
  exact ⟨by rw [c hxA h_analytic_18, binary_sum_comm (y D)], by rw [binary_sum_comm (x A) z, c h_analytic_18 hxA, binary_sum_comm _ (x A)]⟩

private theorem observable_comparison_of_close [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (hxy : observable_family_close a x y) {Z : characteristic_locus → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : bou_100 Z z) (hyz : finite_group_approximation_condition b y Z f z) : finite_group_approximation_condition (2 * a + 2 * b) x Z f z := by
  intro E hE h_subset_72
  obtain ⟨D, hD⟩ := FiniteWeights_9.homogeneous_tangent_relation hE h_subset_72
  have h_mem_1263 := hyz D hD.siegel_uniformization_data hD.coordinate_derivation_criterion
  have hm := FiniteWeights_9.IndependentTriple.left hD fun p => -p.1
  have hp := FiniteWeights_9.IndependentTriple.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := FiniteWeights_9.IndependentTriple.right hm f
  have hp' := FiniteWeights_9.IndependentTriple.right hp f
  have s1 := hxy _ D (FiniteWeights_9.IndependentTriple.eventually_norm_sub_fderiv_le_second_variable hm)
  have mul_vec_eq_zero_of_det_ne_zero := hxy _ _ (FiniteWeights_9.IndependentTriple.eventually_norm_sub_fderiv_le_second_variable hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 mul_vec_eq_zero_of_det_ne_zero
  set AffineLieEmbedding : characteristic_locus → Γ := fun ω => E ω + -D ω
  set LieSupportProjector : characteristic_locus → Γ := fun ω => E ω + f (Z ω)
  set D' : characteristic_locus → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : FiniteWeights_9.IndependentTriple A D'' Z) => orthogonal_add_left_comm hx hy h hz
  have d1 := dist_translate_scaled_sum (x LieSupportProjector) (y D ⊞₂ z) (x LieSupportProjector) (y D' ⊞₂ z)
  have d2 := dist_translate_scaled_sum (x LieSupportProjector ⊞₂ y D') z (x AffineLieEmbedding ⊞₂ y D') z
  have d3 := dist_translate_scaled_sum (x AffineLieEmbedding) (y D' ⊞₂ z) (x AffineLieEmbedding) (y D ⊞₂ z)
  have analytic_complexity_bound := dist_translate_scaled_sum (x AffineLieEmbedding ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at analytic_complexity_bound
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 analytic_complexity_bound
  have h_loc_8389 := bou_100.mono hz (FiniteWeights_9.coordinate_pair_relation E Z)
  have hxE := bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx hE) (FiniteWeights_9.observable_relation_prime_power_zero_one E Z)
  have hxF := bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx hp.siegel_uniformization)
    (FiniteWeights_9.observable_relation_comp_1 (fun p : Γ × Δ => p.1 + f p.2) (exi_114 E Z))
  rw [← (indep_dist_and_assoc (Indep.indep_pair_reassoc hD.indA hD.coordinate_derivation_criterion).2 (hy.preserved_under_nonneg_shift D hD.siegel_uniformization_data)
    (Eqv.exists_base_coordinates_of_galois_stable_line hy.eqv hD.siegel_uniformization_data) (fun g hg => by rw [smul_box_add, hxF g hg, h_loc_8389 g hg])
    (fun g hg => by rw [smul_box_add, hxE g hg, h_loc_8389 g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x LieSupportProjector ⊞₂ z)) (y D' ⊞₂ (x AffineLieEmbedding ⊞₂ z)) (y D ⊞₂ (x AffineLieEmbedding ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x LieSupportProjector ⊞₂ z)) (y D' ⊞₂ (x LieSupportProjector ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x AffineLieEmbedding ⊞₂ y D) (x E ⊞₂ y D)]

private theorem equivariant_filtration_smul_valuation [Fintype Γ] (ϱ : NNReal) : EquivariantFiltrationAssignment fun E : characteristic_locus → Γ => ϱ • witt_lift_matrix_condition W E :=
  ⟨fun g E hE => by rw [smul_comm, valuation_assignment_equivariant g E hE], fun E hE p hp => by
    rw [bilinear_form_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (mem_polar_cone_of_local hE.1 p hp)⟩

private theorem valuation_matrix_smul_1 [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : characteristic_locus → Δ} (κ : Δ → Γ) :
    finite_group_approximation_condition 0 (fun E : characteristic_locus → Γ => ϱ • witt_lift_matrix_condition W E) Z κ (ϱ • witt_lift_matrix_condition W Z) := by
  intro D hD analytic_continuity_21
  have h_loc_24996 := FiniteWeights_9.observable_relation_comp_1 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (exi_114 D Z)
  have h_loc_9861 := FiniteWeights_9.observable_relation_comp_1 (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (exi_114 (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at h_loc_24996 h_loc_9861
  rw [← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box, ← (independent_sum_and_orthogonality (FiniteWeights_9.shift hD analytic_continuity_21 κ).2).1,
    ← (independent_sum_and_orthogonality analytic_continuity_21).1, valuation_matrix_eq_of_same_fibers (W := W) h_loc_24996 h_loc_9861, dist_self]

variable [W.IsDense]

theorem independence_of_disjoint_support {I I' : Finset prime_measure_index} (hd : Disjoint I I') {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) (hZ' : DependsOn Z' (I' : Set prime_measure_index)) {x y : W.M.F}
    (hx : supported_on_variables I x) (hy : supported_on_variables I' y) (hN : mem_polar_cone_1 x) (hN₀ : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map Z x)) :
    dist (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) (filtration_level_condition_bounded_filtration_map Z x ⊞₂ filtration_level_condition_bounded_filtration_map Z' y) ^ 2 ≤
      2 * dist x (filtration_level_condition_bounded_filtration_map Z x) * isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map Z' y)) := by
  obtain ⟨hxF, h_arg_5058, hxn⟩ := bounded_projection_pairing Z x
  obtain ⟨definable_irreducible_chart_criterion, h_arg_4102, -⟩ := bounded_projection_pairing Z' y
  set x₀ := filtration_level_condition_bounded_filtration_map Z x
  set y₀ := filtration_level_condition_bounded_filtration_map Z' y
  set p := filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y₀)
  have h_loc_2345 : supported_on_variables I x₀ := bounded_filtration_map_supported int_109 x
  have h_loc_13753 : supported_on_variables I' y₀ := bounded_filtration_map_supported hZ' y
  have e1 : matrix_family_bilinear_form x y₀ = 0 := bilinear_eq_zero_of_disjoint_support hd hN hx h_loc_13753
  have e2 : matrix_family_bilinear_form x₀ y₀ = 0 := bilinear_eq_zero_of_disjoint_support hd hN₀ h_loc_2345 h_loc_13753
  have spe_100 : matrix_family_bilinear_form y x₀ = 0 := by rw [matrix_family_pairing_comm]; exact bilinear_eq_zero_of_disjoint_support hd hN₀ h_loc_2345 hy
  obtain ⟨hc, nonvanishing_on_closed_ball_of_frequently⟩ := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (exi_114 Z Z')
  have hu : bou_100 (exi_114 Z Z') (x₀ ⊞₂ y₀) := hc.box _ (bou_100.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (bou_100.mono definable_irreducible_chart_criterion fun _ _ h => congrArg Prod.snd h)
  have hA : isi_100 (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) ≤ isi_100 p :=
    FiniteWeights_9.projection_norm_mono hc nonvanishing_on_closed_ball_of_frequently fun v wed_100 => FiniteWeights_9.polar_cone_disjoint_support_bound hd hZ' hN hx hy
      fun g J hg' hg blo_104 => wed_100 g (by
        show (fun ω => (prime_power_lift_condition_reindex g Z ω, prime_power_lift_condition_reindex g Z' ω)) = exi_114 Z Z'
        rw [reindex_eq_of_disjoint int_109 hg blo_104.symm, hg'])
  have hC : dist x x₀ - isi_100 (exi_148 y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨h_mem_2316, h_arg_9690⟩ := supported_box_cone_and_closed (X := W.M.F) I
    have h1 : dist (prime_block_transform I (x ⊞₂ y₀)) (prime_block_transform I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [prime_block_transform] using (Had_100.lipschitz_with_proj (BoxCone.clo_100 h_mem_2316 h_arg_9690)).dist_le_mul _ p
    have h_loc_17082 : bou_100 (exi_114 Z Z') p := (closed_cone_projection_spec hc nonvanishing_on_closed_ball_of_frequently _).1
    rw [FiniteWeights_9.block_transform_disjoint hd hN hx h_loc_13753, prime_block_transform_compatibility hd int_109 hZ' h_loc_17082] at h1
    obtain ⟨h_loc_5869, h_arg_14182⟩ := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z
    have stable_subspace_of_commuting_span : dist x x₀ ^ 2 + dist x₀ (filtration_level_condition_bounded_filtration_map Z p) ^ 2 ≤ dist x (filtration_level_condition_bounded_filtration_map Z p) ^ 2 :=
      (Had_100.proj_mem_and_sub_mem (BoxCone.clo_100 h_loc_5869 h_arg_14182) x).2 _ (bounded_projection_pairing Z p).1
    have h_loc_16003 := dist_triangle x (x ⊞₂ exi_148 y₀) (filtration_level_condition_bounded_filtration_map Z p)
    rw [MetricCone.dist_add_right_1] at h_loc_16003
    nlinarith [sq_nonneg (dist x₀ (filtration_level_condition_bounded_filtration_map Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := filtration_level_condition_bounded_filtration_map Z p)]
  have hB : isi_100 p ^ 2 ≤ isi_100 x₀ ^ 2 + isi_100 y₀ ^ 2 + 2 * dist x x₀ * isi_100 (exi_148 y₀) := by
    have hw : isi_100 (x ⊞₂ y₀) ^ 2 = isi_100 p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      FiniteWeights_9.projection_pythagoras hc nonvanishing_on_closed_ball_of_frequently _
    rw [norm_add_sq_1, e1, hxn] at hw
    rcases le_total (dist x x₀) (isi_100 (exi_148 y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), matrix_norm_nonneg (exi_148 y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) ^ 2 ≤ isi_100 (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * matrix_family_bilinear_form (x ⊞₂ y) (x₀ ⊞₂ y₀) - isi_100 (x₀ ⊞₂ y₀) ^ 2) :=
    (closed_cone_projection_spec hc nonvanishing_on_closed_ball_of_frequently (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := bilinear_form_sum_lower_bound x y x₀ y₀
  rw [h_arg_5058, e1, spe_100, h_arg_4102] at hip
  have h_loc_23147 : isi_100 (x₀ ⊞₂ y₀) ^ 2 = isi_100 x₀ ^ 2 + isi_100 y₀ ^ 2 := by rw [norm_add_sq_1, e2]; ring
  have hA2 := pow_le_pow_left₀ (matrix_norm_nonneg _) hA 2
  rw [dist_comm]
  nlinarith

theorem polar_comparison_of_indep {Z₁ : characteristic_locus → Γ'} {Z₂ : characteristic_locus → Δ'} (h : Indep Z₁ Z₂) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (int_109 : observable_relation Z Z₁) (hZ' : observable_relation Z' Z₂) {x y : W.M.F} (hx : bou_100 Z₁ x) (hy : bou_100 Z₂ y) (hN : mem_polar_cone_1 x)
    (hN₀ : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map Z x)) : dist (filtration_level_condition_bounded_filtration_map (exi_114 Z Z') (x ⊞₂ y)) (filtration_level_condition_bounded_filtration_map Z x ⊞₂ filtration_level_condition_bounded_filtration_map Z' y) ^ 2 ≤ 2 * dist x
    (filtration_level_condition_bounded_filtration_map Z x) * isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map Z' y)) := by
  obtain ⟨g, I, I', h_le_57, hI, hI'⟩ := FiniteWeights_9.exists_reindex_disjoint_dependencies h
  have e : ∀ {Γ : Type} (Z : characteristic_locus → Γ) (u : W.M.F), filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g Z) (g • u) = g • filtration_level_condition_bounded_filtration_map Z u :=
    fun Z u => (smul_bounded_filtration_map g Z u).symm
  have h := independence_of_disjoint_support (Z := prime_power_lift_condition_reindex g Z) (Z' := prime_power_lift_condition_reindex g Z') h_le_57
    (FiniteWeights_9.depends_on_of_relation hI fun _ _ h => int_109 _ _ h)
    (FiniteWeights_9.depends_on_of_relation hI' fun _ _ h => hZ' _ _ h)
    ((bou_100.smul hx g).supported_on_of_depends_on hI) ((bou_100.smul hy g).supported_on_of_depends_on hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← smul_box_add, show exi_114 (prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g Z') = prime_power_lift_condition_reindex g (exi_114 Z Z') from rfl, e, e, e, ← smul_box_add,
    (kernel_projector_smul _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem filtration_map_independent_sum {Z₁ : characteristic_locus → Γ} {Z₃ : characteristic_locus → Θ} {Z : characteristic_locus → Γ'} (h : Indep Z₁ Z₃)
    (int_109 : observable_relation Z Z₃) {x₁ u : W.M.F}
    (n₁ : mem_polar_cone_1 x₁) (f₁ : bou_100 Z₁ x₁) (hu : bou_100 Z₃ u) : filtration_level_condition_bounded_filtration_map (exi_114 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ filtration_level_condition_bounded_filtration_map Z u := by
  have homogeneous_component_eq_self_1 : filtration_level_condition_bounded_filtration_map Z₁ x₁ = x₁ := Had_100.pro_108
      (BoxCone.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z₁).1 (box_cone_and_is_closed_of_bounded_parameters Z₁).2) f₁
  have h := polar_comparison_of_indep h (fun _ _ h => h) int_109 f₁ hu n₁ (by rw [homogeneous_component_eq_self_1]; exact n₁)
  rw [homogeneous_component_eq_self_1, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem filtration_add_independent {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} {Z : characteristic_locus → Γ'} (h : Indep Z₂ Z₃) (int_109 : observable_relation Z Z₃)
    {x₂ u : W.M.F} (n₂ : mem_polar_cone_1 x₂) (f₂ : bou_100 Z₂ x₂) (hu : bou_100 Z₃ u) : filtration_level_condition_bounded_filtration_map Z (x₂ ⊞₂ u) = filtration_level_condition_bounded_filtration_map Z u := by
  refine projection_eq_of_pairings_eq (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 fun v wed_100 => ?_
  have h' := (polar_cone_of_indep h n₂ zero_mem_polar_cone_1 (by rw [box_zero_eq_top]; exact n₂) f₂ (fun g _ => pri_109 g) hu
    (bou_100.mono wed_100 int_109)).2.1
  rwa [zero_box_add_1, show matrix_family_bilinear_form x₂ (0 : W.M.F) = 0 by simp [matrix_family_bilinear_form, isi_100], zero_add] at h'

theorem polar_pair_parameter_bound {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} {Z₃ : characteristic_locus → Θ} {Z : characteristic_locus → Γ'}
    (h₁ : Indep Z₁ (exi_114 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (int_109 : observable_relation Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : mem_polar_cone_1 x₁) (f₁ : bou_100 Z₁ x₁) (n₂ : mem_polar_cone_1 x₂) (f₂ : bou_100 Z₂ x₂) (hu : bou_100 Z₃ u) : filtration_level_condition_bounded_filtration_map (exi_114 Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ filtration_level_condition_bounded_filtration_map Z u := by
  have hfix : bou_100 (exi_114 Z₂ Z₃) (x₂ ⊞₂ u) :=
    (box_cone_and_is_closed_of_bounded_parameters (exi_114 Z₂ Z₃)).1.box _ (bou_100.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (bou_100.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [filtration_map_independent_sum h₁ (fun _ _ h => int_109 _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    filtration_add_independent h₂ int_109 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem valuation_le_iff_inv_mul_mem_comap {x y : (characteristic_locus → Γ) → W.M.F} : Le x y ↔ observable_family_close 0 x y := by
  unfold Le observable_family_close; simp only [dist_le_zero]

omit [W.IsDense] in
theorem comparison_iff_forall_uniformizations {δ : ℝ} {x y : (characteristic_locus → Γ) → W.M.F} : observable_family_close δ x y ↔ ∀ E', siegel_uniformization_1 E' → finite_group_approximation_condition δ x E'
    id (y E') := by
  exact ⟨fun h E' hle_121 E hE hind => h E E' (uniform_pair_iff.2 ⟨hE, hle_121, hind⟩), fun h E E' h_loc_108 =>
    have ⟨hE, hle_121, hind⟩ := uniform_pair_iff.1 h_loc_108
    h E' hle_121 E hE hind⟩

omit [W.IsDense] in
theorem dist_of_independent_shift {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {Z : characteristic_locus → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : bou_100 Z y) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : finite_group_approximation_condition δ x Z f y := by
  intro E' hle_121 h_arg_11545
  obtain ⟨g, rfl, h_lt_599⟩ := FiniteWeights_9.exists_disjoint_reindexing hE hle_121 hi h_arg_11545
  have wed_100 : prime_power_lift_condition_reindex g (fun ω => E ω + f (Z ω)) = fun ω => prime_power_lift_condition_reindex g E ω + f (Z ω) := by
    conv_rhs => rw [← h_lt_599]
    rfl
  rwa [← wed_100, ← hx g _ (FiniteWeights_9.shift hE hi f).1, ← hx g E hE, ← hy g h_lt_599,
    ← smul_box_add, ← smul_box_add, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (characteristic_locus → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box, h E E' hu]

omit [W.IsDense] in
theorem valuation_matrix_le_self : Le (witt_lift_matrix_condition W : (characteristic_locus → Γ) → W.M.F) (witt_lift_matrix_condition W) := by
  intro E E' hu
  obtain ⟨hE, -, h_loc_17983⟩ := uniform_pair_iff.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (FiniteWeights_9.shift hE h_loc_17983 id).2
  rw [← (independent_sum_and_orthogonality hs).1, ← (independent_sum_and_orthogonality h_loc_17983).1]
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [exi_114, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem equivariant_valuation_assignment : EquivariantFiltrationAssignment (witt_lift_matrix_condition W : (characteristic_locus → Γ) → W.M.F) := by
  exact ⟨valuation_assignment_equivariant, fun _ hE => mem_polar_cone_of_local hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.local_data_add_nsmul {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 (exi_114 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, hle_121, h_loc_17983⟩ := uniform_pair_iff.1 hE
    have hs := FiniteWeights_9.shift hE h_loc_17983 fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (uniform_pair_iff.2 ⟨hs.1, hle_121, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem finite_group_approximation_condition.box {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) {Z : characteristic_locus → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : bou_100 Z y) (hy' : bou_100 Z y') (h : finite_group_approximation_condition δ x Z f y) : finite_group_approximation_condition δ x Z f (y ⊞₂ y') := by
  intro E hE h_subset_72
  have hs := FiniteWeights_9.shift hE h_subset_72 f
  rw [(indep_dist_and_assoc hs.2 (hx.preserved_under_nonneg_shift _ hs.1) (Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv hs.1) hy hy').2,
    (indep_dist_and_assoc h_subset_72 (hx.preserved_under_nonneg_shift E hE) (Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv hE) hy hy').2]
  exact (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE h_subset_72)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.valuation_bound_mono_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ h_loc_11591 : ℝ≥0} (h : Le x fun E => ϱ • witt_lift_matrix_condition W E)
    (h_loc_1054 : ϱ ≤ h_loc_11591) : Le x fun E => h_loc_11591 • witt_lift_matrix_condition W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, h_loc_11591 = ϱ + t := ⟨h_loc_11591 - ϱ, (add_tsub_cancel_of_le h_loc_1054).symm⟩
  rw [← add_smul_add_smul_same, ← add_smul_add_smul_same]
  exact congrArg (· ⊞₂ (t • witt_lift_matrix_condition W E')) (h E E' hu)

theorem bilinear_form_nonneg_of_equivariant {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hf : Le x x) {E : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 E) {u : W.M.F} (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, h_loc_20039⟩ := exists_independent_subset_rank_bound Γ (Loc.exi_114 hE.1 (FiniteMeasureModels.loc_finite_coordinate_projection I))
  have hs := FiniteWeights_9.shift hD h_loc_20039 fun p => p.1
  have hle := hf E D (uniform_pair_iff.2 ⟨hE, hD, Indep.symm (FiniteWeights_9.joint_independence_left h_loc_20039)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have hei_109 := MetricCone.pairing_box_add_of_opposite u (x fun ω => D ω + E ω) (x D)
  rw [MetricCone.matrix_family_pairing_comm u, MetricCone.matrix_family_pairing_comm u, bilinear_form_eq_zero_of_indep (FiniteWeights_9.indep_right_of_joint hs.2)
      (hx.preserved_under_nonneg_shift _ hs.1) (Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv hs.1) hI, bilinear_form_eq_zero_of_indep
      (FiniteWeights_9.indep_right_of_joint h_loc_20039) (hx.preserved_under_nonneg_shift D hD) (Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv hD) hI, hle,
    MetricCone.binary_sum_comm] at hei_109
  have height_bound_prod := (polar_cone_of_indep h_loc_20039 (hx.preserved_under_nonneg_shift D hD) zero_mem_polar_cone_1
    (by rw [MetricCone.box_zero_eq_top]; exact hx.preserved_under_nonneg_shift D hD) (Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv hD)
    (fun g _ => pri_109 g)
    (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx.eqv hE) (FiniteWeights_9.observable_relation_prime_power_zero_one E (fin_110 I)))
    (bou_100.mono hI (FiniteWeights_9.coordinate_pair_relation E (fin_110 I)))).2.1
  rw [MetricCone.zero_box_add_1, MetricCone.bilinear_form_zero_right, zero_add, MetricCone.matrix_family_pairing_comm] at height_bound_prod
  linarith [MetricCone.matrix_family_pairing_comm ((x D) ⊞₂ (x E)) u]

theorem equivariant_approximation_bound {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E)
    {Z : characteristic_locus → Δ} (int_109 : Loc Z) (κ : Δ → Γ) : finite_group_approximation_condition (2 * δ) x Z κ (ϱ • witt_lift_matrix_condition W Z) := by
  simpa using observable_comparison_of_close hx (equivariant_filtration_smul_valuation ϱ) h
    (fun g hg => by rw [smul_comm, bounded_parameter_set_of_loc int_109 g hg]) (valuation_matrix_smul_1 ϱ κ)

theorem independent_shift_identity {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • witt_lift_matrix_condition W E)
    {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • witt_lift_matrix_condition W Z = x E ⊞₂ ϱ • witt_lift_matrix_condition W Z := by
  simpa using equivariant_approximation_bound hx (valuation_le_iff_inv_mul_mem_comap.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem PeriodUniformization {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (h : Le x y) {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : bou_100 Z z) (h' : finite_group_approximation_condition 0 y Z f z) : finite_group_approximation_condition 0 x Z f z := by
  simpa using observable_comparison_of_close hx hy (valuation_le_iff_inv_mul_mem_comap.1 h) hz h'

theorem Le.trans {x y z : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine valuation_le_iff_inv_mul_mem_comap.2 (comparison_iff_forall_uniformizations.2 fun E hE => ?_)
  simpa using observable_comparison_of_close hx hy (valuation_le_iff_inv_mul_mem_comap.1 h) (Eqv.exists_base_coordinates_of_galois_stable_line hz hE) (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 h') E hE)

theorem dist_le_of_observable_family_close {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E)
    {E₁ E₂ : characteristic_locus → Γ} (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (exi_114 E₁ E₂) := Loc.exi_114 h₁.1 h₂.1
  obtain ⟨A, hA, h_loc_6647⟩ := exists_independent_subset_rank_bound Γ hPl
  have h_loc_13344 := Indep.finite_polynomial_system_estimate hA h_loc_6647 fun p => Equiv.subLeft p.1
  have h_le_6526 : siegel_uniformization_1 fun ω => E₁ ω - A ω := h_loc_13344.1
  have h_loc_679 : siegel_uniformization_1 fun ω => E₂ ω - A ω := (Indep.finite_polynomial_system_estimate hA h_loc_6647 fun p => Equiv.subLeft p.2).1
  have exists_square_parameter_configuration : ∀ {E : characteristic_locus → Γ}, siegel_uniformization_1 E → Indep A E →
      dist (x E ⊞₂ ϱ • witt_lift_matrix_condition W fun ω => E ω - A ω) (x A ⊞₂ ϱ • witt_lift_matrix_condition W fun ω => E ω - A ω) ≤ δ := by
    intro E hE h_loc_3018
    have h := h A (fun ω => E ω - A ω) <| siegel_uniformization_1.comp (uniform_pair_iff.2
      ⟨hA, hE, h_loc_3018⟩) (uniform_fibers_of_equiv ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • witt_lift_matrix_condition W fun ω => E₁ ω - A ω
  set c₂ := ϱ • witt_lift_matrix_condition W fun ω => E₂ ω - A ω
  have h_loc_16477 : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [binary_sum_comm (x E₁), binary_sum_comm (x E₂)]
    exact (indep_dist_and_assoc h_loc_13344.2 ((equivariant_filtration_smul_valuation ϱ).preserved_under_nonneg_shift _ h_le_6526)
      (fun g hg => by rw [smul_comm, bounded_parameter_set_of_loc h_le_6526.1 g hg]) (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx h₁)
      (FiniteWeights_9.observable_relation_prime_power_zero_one E₁ E₂)) (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hx h₂) (FiniteWeights_9.coordinate_pair_relation E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : characteristic_locus → Γ}, Loc Y →
      observable_relation (exi_114 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (exi_114 Y fun ω => E₁ ω - E₂ ω) →
      H (exi_114 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (entropy_le_of_observable (Loc.exi_114 hY hVl) hf).trans (joint_entropy_le_add hY hVl)
  have hb₁ := hbound h_loc_679.1 <| observable_of_factorization (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound h_le_6526.1 <| observable_of_factorization (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [dist_smul_smul_1]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [prime_power_shift_estimate (W := W) h_le_6526.1 h_loc_679.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, dist_translate_scaled_sum (x A) c₁ (x A) c₂, dist_translate_scaled_sum (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), exists_square_parameter_configuration h₁ (FiniteWeights_9.joint_independence_left h_loc_6647),
    exists_square_parameter_configuration h₂ (FiniteWeights_9.indep_right_of_joint h_loc_6647)]

theorem equivariant_filtration_local_estimate {δ : ℝ} {q : (characteristic_locus → Γ) → W.M.F} (hq : EquivariantFiltrationAssignment q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • witt_lift_matrix_condition W E) {Z : characteristic_locus → Δ} (int_109 : Loc Z) {f : Δ → Γ} (hf : siegel_uniformization_1 (f ∘ Z))
    {y : W.M.F} (hy : bou_100 Z y) (h' : finite_group_approximation_condition δ q Z f y) : isi_100 (q (f ∘ Z)) ^ 2 - δ * isi_100
    (q (f ∘ Z)) ≤ matrix_family_bilinear_form (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := int_109
  obtain ⟨E, J, hIJ, hE, hB⟩ := finsupp_dual_coordinate_relation Γ I
  have h_le_6873 := FiniteMeasureModels.depends_on_of_finite_support hB
  have h_subset_72 : Indep E Z := indep_of_disjoint_supports h_le_6873 hI hIJ.symm
  have hS := FiniteWeights_9.shift hE h_subset_72 f
  have hqV := bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line hq.eqv hf) (FiniteWeights_9.observable_relation_comp_1 f Z)
  have h₁ := (pairing_sub_le_dist_mul_norm (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE h_subset_72) (matrix_norm_nonneg _))
  have h₂ := pairing_box_add_of_opposite (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [pairing_self_eq_norm_sq, bilinear_form_eq_zero_of_indep hS.2 (hq.preserved_under_nonneg_shift _ hS.1) (Eqv.exists_base_coordinates_of_galois_stable_line hq.eqv hS.1) hy, add_zero] at h₂
  have h_loc_15241 : Indep (f ∘ Z) E := Indep.symm (Indep.mono h_subset_72
    (FiniteWeights_9.random_variable_relation_refl E) (FiniteWeights_9.observable_relation_comp_1 f Z))
  have hshift := h (f ∘ Z) E (uniform_pair_iff.2 ⟨hf, hE, h_loc_15241⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := FilteredNilpotentGenerators.adj_100 (W := W) (FilteredNilpotentGenerators.extract_weighted_indices J)
  have h_loc_13237 := FilteredNilpotentGenerators.weighted_condition_of_power_series (W := W) (B := FilteredNilpotentGenerators.extract_weighted_indices J) (show supported_on_variables J ((1 : residue_coordinate_space)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.exists_base_coordinates_of_galois_stable_line hq.eqv hE).supported_on_of_depends_on h_le_6873)
  have h_loc_22280 : ∀ {w : W.M.F}, bou_100 Z w → (FilteredNilpotentGenerators.top W (FilteredNilpotentGenerators.extract_weighted_indices J)).weighted_witt_matrix_condition
      (FilteredNilpotentGenerators.exi_106 W (FilteredNilpotentGenerators.extract_weighted_indices J)) w :=
    fun hw => FilteredNilpotentGenerators.local_affine_relation (show finite_prime_integrable_all_steps W J ((1 : residue_coordinate_space)⁻¹ • _) by
      rw [inv_one, one_smul]; exact supported_on_variables.exists_common_exceptional_integer (hw.supported_on_of_depends_on hI) hIJ.symm)
  have log_height_add_le_of_finrank_le := (hO.smul ϱ).pairing_box_add_of_opposite
    ((hO.smul ϱ).weighted_condition_iff_elimination.2 ((hO.weighted_condition_iff_elimination.1 (h_loc_22280 hqV)).bilinear_rat_smul_left ϱ))
    ((hO.smul ϱ).weighted_condition_iff_elimination.2 ((hO.weighted_condition_iff_elimination.1
        (hO.weighted_matrix_condition_add_2 h_loc_13237 (h_loc_22280 hy))).bilinear_rat_smul_left ϱ))
  rw [FilteredNilpotentGenerators.Is.top hB] at log_height_add_le_of_finrank_le
  have h₃ := pairing_box_add_of_opposite (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • witt_lift_matrix_condition W E)
  rw [hshift, log_height_add_le_of_finrank_le] at h₃
  have height_bound_prod := (polar_cone_of_indep h_subset_72 (hq.preserved_under_nonneg_shift E hE) (fun p _ => by simp [matrix_family_bilinear_form, isi_100, dist_comm])
    (by rw [box_zero_eq_top]; exact hq.preserved_under_nonneg_shift E hE) (Eqv.exists_base_coordinates_of_galois_stable_line hq.eqv hE)
    (fixed_points_box_cone_is_closed (X := W.M.F) {g | prime_power_lift_condition_reindex g E = E}).1.zero hy hqV).2.1
  rw [zero_box_add_1, show matrix_family_bilinear_form (q E) (0 : W.M.F) = 0 by simp [matrix_family_bilinear_form, isi_100]] at height_bound_prod
  rw [FiniteWeights_9.norm_eq_of_equivalent_events hq.eqv hS.1 hf, matrix_family_pairing_comm _ (q E ⊞₂ y)] at *
  rw [matrix_family_pairing_comm (q (f ∘ Z))]
  linarith

theorem equivariant_filtration_integral_bound {δ : ℝ} {y q : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (hq : EquivariantFiltrationAssignment q) (h : observable_family_close δ y q)
    {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) : isi_100 (y E) ≤ isi_100 (q E) + isi_100 (exi_148 (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', hle_121, h_arg_1529⟩ := exists_independent_subset_rank_bound Γ hE.1
  have h_loc_17983 := Indep.symm h_arg_1529
  have hS := FiniteWeights_9.shift hE h_loc_17983 fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (FiniteWeights_9.shift hle_121 h_arg_1529 fun c => c).2
  have hd := h E E' (uniform_pair_iff.2 ⟨hE, hle_121, h_loc_17983⟩)
  set F : characteristic_locus → Γ := fun ω => E ω + E' ω
  have h_loc_10654 := hq.preserved_under_nonneg_shift E' hle_121
  have h_loc_17049 := Eqv.exists_base_coordinates_of_galois_stable_line hq.eqv hle_121
  have h_loc_14014 : ∀ {G : characteristic_locus → Γ}, Indep E' G → bou_100 G (y G) → filtration_level_condition_bounded_filtration_map G (y G ⊞₂ q E') = y G :=
    fun hG h_loc_24887 => by
      rw [binary_sum_comm, filtration_add_independent hG (FiniteWeights_9.random_variable_relation_refl _) h_loc_10654 h_loc_17049 h_loc_24887]
      exact Had_100.pro_108 (fixed_points_subgroup_nonempty_closed_convex _) h_loc_24887
  have hK₀ : BoxCone {p : W.M.F | admissible_point p} ∧ IsClosed {p : W.M.F | admissible_point p} := by
    simpa [admissible_point] using fixed_points_box_cone_is_closed (X := W.M.F) Set.univ
  have hK₁ := fixed_points_box_cone_is_closed (X := W.M.F) {g | prime_power_lift_condition_reindex g E = E}
  have hK₂ := fixed_points_box_cone_is_closed (X := W.M.F) {g | prime_power_lift_condition_reindex g F = F}
  have h_le_2863 := exists_rescaled_parameter_bounds hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v wed_100 => by
      change filtration_level_condition_bounded_filtration_map E v ∈ {p : W.M.F | admissible_point p}
      rw [bounded_filtration_map_projection (Z' := F) (Indep.symm hS') wed_100]
      exact Had_100.proj_mem (BoxCone.clo_100 hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change isi_100 (filtration_level_condition_bounded_filtration_map E (y E ⊞₂ q E')) ^ 2 + isi_100 (filtration_level_condition_bounded_filtration_map F (y E ⊞₂ q E')) ^ 2 ≤
    isi_100 (y E ⊞₂ q E') ^ 2 + isi_100 (exi_148 (y E ⊞₂ q E')) ^ 2 at h_le_2863
  have hp₀ : exi_148 (y E ⊞₂ q E') = exi_148 (y E) := by
    rw [binary_sum_comm]; exact (indep_sum_polar_properties h_arg_1529 h_loc_10654 h_loc_17049 (Eqv.exists_base_coordinates_of_galois_stable_line hy hE)).1
  have hn : isi_100 (y E ⊞₂ q E') ^ 2 = isi_100 (y E) ^ 2 + isi_100 (q E') ^ 2 := by
    rw [norm_add_sq_1, matrix_family_pairing_comm, bilinear_form_eq_zero_of_indep h_arg_1529 h_loc_10654 h_loc_17049 (Eqv.exists_base_coordinates_of_galois_stable_line hy hE)]; ring
  rw [h_loc_14014 h_arg_1529 (Eqv.exists_base_coordinates_of_galois_stable_line hy hE), hp₀, hn, FiniteWeights_9.norm_eq_of_equivalent_events hq.eqv hle_121 hE] at h_le_2863
  have hlip := (Had_100.lipschitz_with_proj (fixed_points_subgroup_nonempty_closed_convex (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (filtration_level_condition_bounded_filtration_map F (y F ⊞₂ q E')) (filtration_level_condition_bounded_filtration_map F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, h_loc_14014 (Indep.symm hS.2) (Eqv.exists_base_coordinates_of_galois_stable_line hy hS.1)] at hlip
  have h_loc_16003 : isi_100 (y F) ≤ isi_100 (filtration_level_condition_bounded_filtration_map F (y E ⊞₂ q E')) + δ := by
    unfold isi_100; linarith [dist_triangle (y F) (filtration_level_condition_bounded_filtration_map F (y E ⊞₂ q E')) 0]
  rw [FiniteWeights_9.norm_eq_of_equivalent_events hy hS.1 hE] at h_loc_16003
  nlinarith [matrix_norm_nonneg (filtration_level_condition_bounded_filtration_map F (y E ⊞₂ q E')), matrix_norm_nonneg (q E), matrix_norm_nonneg (exi_148 (y E)),
    mul_nonneg (matrix_norm_nonneg (q E)) (matrix_norm_nonneg (exi_148 (y E)))]

end Ari_102.PrimeLocalAnalysis
