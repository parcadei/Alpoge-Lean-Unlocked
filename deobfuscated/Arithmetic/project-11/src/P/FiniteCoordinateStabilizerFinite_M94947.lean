module

public import P.EventuallyNormSubFderivLeSecondVariabl_M36795

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteWeights_9
open MetricCone Had_100

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X}

theorem projection_norm_mono (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form z' u) :
    isi_100 (proj 𝒦 z) ≤ isi_100 (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := closed_cone_projection_spec h hc z
  have h₁ := (closed_cone_projection_spec h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (abs_bilinear_form_le_1 (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [matrix_norm_nonneg (proj 𝒦 z')]

theorem projection_eq_of_optimality (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, matrix_family_bilinear_form z v ≤ matrix_family_bilinear_form u v)
    (e' : isi_100 u ^ 2 ≤ matrix_family_bilinear_form z u) : proj 𝒦 z = u := by
  have short := projection_norm_mono h hc e
  rw [pro_108 (h.clo_100 hc) hu] at short
  have mab_100 := (closed_cone_projection_spec h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (matrix_norm_nonneg _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem projection_pythagoras (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    isi_100 z ^ 2 = isi_100 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_symm_integral, (closed_cone_projection_spec h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction residue_coordinate_space X] [MetricSpace X] [MetricCone X] [Had_100 X] [IsIsometricSMul residue_coordinate_space X]
  [SMulCommClass residue_coordinate_space ℝ≥0 X] {Δ : Type}

def finite_coordinate_stabilizer (Z : characteristic_locus → Δ) (J : Finset prime_measure_index) : Subgroup residue_coordinate_space :=
  trace_span_of_paired_scalars (Setoid.ker Z) ⊓ (residue_permutation_subgroup J).subgroupOf (configuration_permutation_subgroup prime_measure_index)

theorem mem_coordinate_stabilizer_iff {Z : characteristic_locus → Δ} {J : Finset prime_measure_index} {g : residue_coordinate_space} : g ∈ finite_coordinate_stabilizer Z J ↔ prime_power_lift_condition_reindex g Z = Z ∧ Renaming g.1 J :=
  and_congr reindex_eq_self_iff_mem_stabilizer.symm Iff.rfl

theorem finite_coordinate_stabilizer_finite (Z : characteristic_locus → Δ) (J : Finset prime_measure_index) : Finite (finite_coordinate_stabilizer Z J) :=
  haveI := finite_residue_permutation_subgroup J
  Finite.of_injective (fun g : finite_coordinate_stabilizer Z J => (⟨g.1.1, g.2.2⟩ : residue_permutation_subgroup J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : residue_permutation_subgroup J => s.1) e))

theorem residue_invariance_of_reindex {I I₀ : Finset prime_measure_index} (hd : Disjoint I I₀) {Z : characteristic_locus → Δ} (int_109 : DependsOn Z (I : Set prime_measure_index))
    {y : X} (hy : supported_on_variables I y) {A : Set X} (hA : NonemptyClosedConvexSet A)
    (h : ∀ (g : residue_coordinate_space) (J : Finset prime_measure_index), prime_power_lift_condition_reindex g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    filtration_level_condition_bounded_filtration_map Z y ∈ A := by
  let F : Finset prime_measure_index → Set X := fun J => {v | ∀ g ∈ finite_coordinate_stabilizer Z (J \ I₀), g • v = v}
  have cc : ∀ J, NonemptyClosedConvexSet (F J) := fun J => (fixed_points_box_cone_is_closed _).1.clo_100 (fixed_points_box_cone_is_closed _).2
  have anti : Antitone F := fun J J' blo_104 v wed_100 g hg =>
    wed_100 g (mem_coordinate_stabilizer_iff.2 ((mem_coordinate_stabilizer_iff.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff blo_104 le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : residue_coordinate_space) (J : Finset prime_measure_index), prime_power_lift_condition_reindex g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun wed_100 g J hg r blo_104 => Set.mem_iInter.1 wed_100 J g (mem_coordinate_stabilizer_iff.2 ⟨hg, ?_⟩),
      fun wed_100 => Set.mem_iInter.2 fun J g hg =>
        wed_100 g _ (mem_coordinate_stabilizer_iff.1 hg).1 (mem_coordinate_stabilizer_iff.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint blo_104]
  have lim := tendsto_proj_antitone cc anti ⟨0, Set.mem_iInter.2 fun J g _ => pri_109 g⟩ y
  rw [inter, renaming_of_reindex_eq hd int_109 hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := finite_coordinate_stabilizer_finite Z (J \ I₀)
  let _ := Fintype.ofFinite (finite_coordinate_stabilizer Z (J \ I₀))
  have : IsIsometricSMul (finite_coordinate_stabilizer Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (finite_coordinate_stabilizer Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun wed_100 g => wed_100 g.1 g.2, fun wed_100 g hg => wed_100 ⟨g, hg⟩⟩
  rw [fixed, ← orbit_average_eq_projection]
  refine weighted_barycenter_mem _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (mem_coordinate_stabilizer_iff.1 g.2).1 (mem_coordinate_stabilizer_iff.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {I I' : Finset prime_measure_index}

theorem dist_add_left_of_prime_support {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : finite_prime_integrable_all_steps W I y)
    (hy' : finite_prime_integrable_all_steps W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (FilteredNilpotentGenerators.extract_weighted_indices I).g⁻¹ • v = v := fun v => by rw [FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul]
  exact (dist_translate_and_assoc (B := FilteredNilpotentGenerators.extract_weighted_indices I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem exists_prime_support_majorant {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : finite_prime_integrable_all_steps W I y) (u : W.M.F) :
    NonemptyClosedConvexSet {w | finite_prime_integrable_all_steps W I w ∧ matrix_family_bilinear_form (x ⊞₂ y) u ≤ matrix_family_bilinear_form (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := prime_support_closed_box_cone (W := W) I
  have cont : Continuous fun w : W.M.F => matrix_family_bilinear_form (x ⊞₂ w) u :=
    continuous_bilinear_form_1.comp ((continuous_pair_add.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.clo_100 closed).convex w hw.1 w' hw'.1 t ht
  have exists_iterate_stable_prime_subset : x ⊞₂ exists_iterate_stable_prime_subset w w' t = exists_iterate_stable_prime_subset (x ⊞₂ w) (x ⊞₂ w') t := by
    refine eq_segment_point_of_dist_le ht ?_ ?_
    · rw [dist_add_left_of_prime_support hN hx hw.1 mem, dist_add_left_of_prime_support hN hx hw.1 hw'.1, dist_interpolate_1 w w' ht]
    · rw [dist_add_left_of_prime_support hN hx mem hw'.1, dist_add_left_of_prime_support hN hx hw.1 hw'.1, dist_segment_right_1 w w' ht]
  have labelled_row_relation := pairing_measure_condition u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [exists_iterate_stable_prime_subset, matrix_family_pairing_comm _ u, matrix_family_pairing_comm _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [matrix_family_pairing_comm _ u, matrix_family_pairing_comm _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem polar_cone_disjoint_support_bound (hd : Disjoint I I') {Z' : characteristic_locus → Δ} (hZ' : DependsOn Z' (I' : Set prime_measure_index)) {x y u : W.M.F}
    (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : supported_on_variables I' y)
    (hu : ∀ (g : residue_coordinate_space) (J : Finset prime_measure_index), prime_power_lift_condition_reindex g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    matrix_family_bilinear_form (x ⊞₂ y) u ≤ matrix_family_bilinear_form (x ⊞₂ filtration_level_condition_bounded_filtration_map Z' y) u := by
  refine (residue_invariance_of_reindex hd.symm hZ' hy (exists_prime_support_majorant hN hx (hy.exists_common_exceptional_integer hd) u) fun g J hg r blo_104 => ?_).2
  refine ⟨(hy.exists_common_exceptional_integer hd).g r blo_104.symm, le_of_eq ?_⟩
  rw [← bilinear_form_smul_invariant_1 g, smul_box_add, hx g J r blo_104.symm, hu g J hg r blo_104]

theorem block_transform_disjoint (hd : Disjoint I I') {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : supported_on_variables I' y) :
    prime_block_transform I (x ⊞₂ y) = x ⊞₂ exi_148 y := by
  obtain ⟨cone, closed⟩ := supported_box_cone_and_closed (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := closed_cone_projection_spec isc_100.1 isc_100.2 y
  have ske_100 : matrix_family_bilinear_form x (exi_148 y) = 0 := hN.bilinear_form_eq_zero_of_polar ⟨I, hx⟩ inv
  refine projection_eq_of_optimality cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v wed_100 => ?_) ?_
  · rw [← bounded_filtration_map_const ()]
    exact polar_cone_disjoint_support_bound hd (fun _ _ _ => rfl) hN hx hy fun g J _ r blo_104 => wed_100 g J r blo_104.symm
  · have h₁ := pairing_box_add_of_opposite (x ⊞₂ y) x (exi_148 y)
    have h₂ := pairing_box_add_of_opposite x x y
    have h₃ := pairing_box_add_of_opposite (exi_148 y) x y
    rw [pairing_self_eq_norm_sq, bilinear_eq_zero_of_disjoint_support hd hN hx hy, matrix_family_pairing_comm] at h₂
    rw [matrix_family_pairing_comm _ x, ske_100, matrix_family_pairing_comm _ y, matrix_family_pairing_comm (exi_148 y)] at h₃
    rw [norm_add_sq_1, ske_100]
    change matrix_family_bilinear_form y (exi_148 y) = isi_100 (exi_148 y) ^ 2 at sq
    linarith

end Ari_102.PrimeLocalAnalysis.FiniteWeights_9
