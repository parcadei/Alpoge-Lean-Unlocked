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
  obtain ⟨hp, h₁, -⟩ := closed_cone_projection_spec h hc z
  obtain ⟨-, -, h₂', -⟩ := closed_cone_projection_spec h hc z'
  nlinarith [e _ hp, h₂' _ hp, matrix_norm_nonneg (proj 𝒦 z'),
    (le_abs_self _).trans (abs_bilinear_form_le_1 (proj 𝒦 z') (proj 𝒦 z))]

theorem projection_eq_of_optimality (h : BoxCone 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, matrix_family_bilinear_form z v ≤ matrix_family_bilinear_form u v) (e' : isi_100 u ^ 2 ≤ matrix_family_bilinear_form z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := closed_cone_projection_spec h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [dist_sq_eq_symm_integral]; linarith [e _ hp, h₂ u hu, matrix_family_pairing_comm (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem projection_pythagoras (h : BoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    isi_100 z ^ 2 = isi_100 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_symm_integral]; linarith [(closed_cone_projection_spec h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction residue_coordinate_space X] [MetricSpace X] [MetricCone X] [Had_100 X] [IsIsometricSMul residue_coordinate_space X]
  [SMulCommClass residue_coordinate_space ℝ≥0 X] {Δ : Type}

def finite_coordinate_stabilizer (Z : characteristic_locus → Δ) (J : Finset prime_measure_index) : Subgroup residue_coordinate_space :=
  trace_span_of_paired_scalars (Setoid.ker Z) ⊓ (residue_permutation_subgroup J).subgroupOf (configuration_permutation_subgroup prime_measure_index)

theorem mem_coordinate_stabilizer_iff {Z : characteristic_locus → Δ} {J : Finset prime_measure_index} {g : residue_coordinate_space} :
    g ∈ finite_coordinate_stabilizer Z J ↔ prime_power_lift_condition_reindex g Z = Z ∧ Renaming g.1 J := by
  rw [finite_coordinate_stabilizer, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← reindex_eq_self_iff_mem_stabilizer]; rfl

theorem finite_coordinate_stabilizer_finite (Z : characteristic_locus → Δ) (J : Finset prime_measure_index) : Finite (finite_coordinate_stabilizer Z J) := by
  have := finite_residue_permutation_subgroup J
  exact Finite.of_injective (fun g : finite_coordinate_stabilizer Z J => (⟨g.1.1, (mem_coordinate_stabilizer_iff.1 g.2).2⟩ : residue_permutation_subgroup J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def residue_coordinate_subgroup (Z : characteristic_locus → Δ) (I₀ : Finset prime_measure_index) : Subgroup residue_coordinate_space where
  carrier := {g | ∃ J : Finset prime_measure_index, prime_power_lift_condition_reindex g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, h_lt_599, h_loc_14347, hgd⟩ ⟨J', h_le_8398, h_le_3261, h_le_545⟩ =>
    ⟨J ∪ J', show prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h Z) = Z by rw [h_le_8398, h_lt_599],
      (h_loc_14347.mono Finset.subset_union_left).mul (h_le_3261.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, h_le_545⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.tendsto_of_flat_valuation_transfer ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, h_lt_599, h_loc_14347, hgd⟩ => ⟨J,
    (congrArg (prime_power_lift_condition_reindex g⁻¹) h_lt_599).symm.trans (congrArg (prime_power_lift_condition_reindex · Z) (inv_mul_cancel g)), h_loc_14347.exi_104, hgd⟩

private theorem fixed_subspace_projection_mem_convex (H : Subgroup residue_coordinate_space) {C : Set X} (hC : NonemptyClosedConvexSet C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : NonemptyClosedConvexSet F := (fixed_points_box_cone_is_closed (H : Set residue_coordinate_space)).1.clo_100 (fixed_points_box_cone_is_closed (H : Set residue_coordinate_space)).2
  have hD : NonemptyClosedConvexSet D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [stable_subset_smul h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [isometry_proj (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (proj_mem hF u) h hH]
  rw [← eq_proj_of_dist_le hF hfix
    (by simpa [pro_108 hD hu] using (lipschitz_with_proj hD).dist_le_mul u (proj F u))]
  simpa using proj_mem hD (proj F u) 1 H.one_mem

theorem residue_invariance_of_reindex {I I₀ : Finset prime_measure_index} (hd : Disjoint I I₀) {Z : characteristic_locus → Δ}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) {y : X} (hy : supported_on_variables I y) {A : Set X} (hA : NonemptyClosedConvexSet A)
    (h : ∀ (g : residue_coordinate_space) (J : Finset prime_measure_index), prime_power_lift_condition_reindex g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    filtration_level_condition_bounded_filtration_map Z y ∈ A := by
  rw [← renaming_of_reindex_eq hd int_109 hy]
  convert fixed_subspace_projection_mem_convex (residue_coordinate_subgroup Z I₀) hA fun g ⟨J, h_lt_599, h_loc_14347, hgd⟩ => h g J h_lt_599 h_loc_14347 hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, h_lt_599, h_loc_14347, hgd⟩ => hz g J h_lt_599 h_loc_14347 hgd,
    fun hz g J h_lt_599 h_loc_14347 hgd => hz g ⟨J, h_lt_599, h_loc_14347, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {I I' : Finset prime_measure_index}

theorem dist_add_left_of_prime_support {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : finite_prime_integrable_all_steps W I y)
    (hy' : finite_prime_integrable_all_steps W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (dist_translate_and_assoc (B := ⟨1, I⟩) hN (by simpa [FilteredNilpotentGenerators.power_series_evaluation_condition] using hx) (by simpa [FilteredNilpotentGenerators.uniform_polynomial_criterion] using hy)
    (by simpa [FilteredNilpotentGenerators.uniform_polynomial_criterion] using hy')).1

theorem exists_prime_support_majorant {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : finite_prime_integrable_all_steps W I y)
    (u : W.M.F) : NonemptyClosedConvexSet {w | finite_prime_integrable_all_steps W I w ∧ matrix_family_bilinear_form (x ⊞₂ y) u ≤ matrix_family_bilinear_form (x ⊞₂ w) u} := by
  have hK := (prime_support_closed_box_cone (W := W) I).1.clo_100 (prime_support_closed_box_cone I).2
  refine ⟨(prime_support_closed_box_cone I).2.inter (isClosed_le continuous_const (continuous_bilinear_form_1.comp
    ((continuous_pair_add.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ exists_iterate_stable_prime_subset w w' t = exists_iterate_stable_prime_subset (x ⊞₂ w) (x ⊞₂ w') t := eq_segment_point_of_dist_le ht
    (by rw [dist_add_left_of_prime_support hN hx hw.1 hg, dist_add_left_of_prime_support hN hx hw.1 hw'.1, dist_interpolate_1 w w' ht])
    (by rw [dist_add_left_of_prime_support hN hx hg hw'.1, dist_add_left_of_prime_support hN hx hw.1 hw'.1, dist_segment_right_1 w w' ht])
  have := pairing_measure_condition u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [matrix_family_pairing_comm u (x ⊞₂ w), matrix_family_pairing_comm u (x ⊞₂ w'), matrix_family_pairing_comm u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem polar_cone_disjoint_support_bound (hd : Disjoint I I') {Z' : characteristic_locus → Δ} (hZ' : DependsOn Z' (I' : Set prime_measure_index))
    {x y u : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) (hy : supported_on_variables I' y)
    (hu : ∀ (g : residue_coordinate_space) (J : Finset prime_measure_index), prime_power_lift_condition_reindex g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    matrix_family_bilinear_form (x ⊞₂ y) u ≤ matrix_family_bilinear_form (x ⊞₂ filtration_level_condition_bounded_filtration_map Z' y) u := by
  have hy' : finite_prime_integrable_all_steps W I y := hy.exists_common_exceptional_integer hd
  refine (residue_invariance_of_reindex hd.symm hZ' hy (exists_prime_support_majorant hN hx hy' u) fun g J hg blo_104 hJI =>
    ⟨hy'.g blo_104 hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J blo_104 hJI.symm, ← hu g J hg blo_104 hJI, ← smul_box_add, bilinear_form_smul_invariant_1]

theorem block_transform_disjoint (hd : Disjoint I I') {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (hy : supported_on_variables I' y) : prime_block_transform I (x ⊞₂ y) = x ⊞₂ exi_148 y := by
  obtain ⟨hp, hyp, -⟩ := closed_cone_projection_spec (isc_100 (X := W.M.F)).1 isc_100.2 y
  have hp' : supported_on_variables ∅ (exi_148 y) := fun g _ _ _ => hp g
  have h0 := bilinear_eq_zero_of_disjoint_support (Finset.disjoint_empty_right I) hN hx hp'
  refine projection_eq_of_optimality (supported_box_cone_and_closed I).1 (supported_box_cone_and_closed I).2
    ((supported_box_cone_and_closed I).1.box _ hx _ fun g J blo_104 _ => hp g) (fun v wed_100 => ?_) ?_
  · simpa [bounded_filtration_map_const] using polar_cone_disjoint_support_bound (Z' := fun _ : characteristic_locus => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ blo_104 hJI => wed_100 g J blo_104 hJI.symm
  · have := pairing_box_add_of_opposite (x ⊞₂ exi_148 y) x y; have := pairing_box_add_of_opposite x x (exi_148 y); have := pairing_box_add_of_opposite y x (exi_148 y)
    rw [norm_add_sq_1, h0, matrix_family_pairing_comm (x ⊞₂ exi_148 y) x, matrix_family_pairing_comm (x ⊞₂ exi_148 y) y,
      matrix_family_pairing_comm (x ⊞₂ y)] at *
    rw [pairing_self_eq_norm_sq, h0] at *
    linarith [bilinear_eq_zero_of_disjoint_support hd hN hx hy, matrix_family_pairing_comm y x, show matrix_family_bilinear_form y (exi_148 y) = isi_100 (exi_148 y) ^ 2 from hyp]

end Ari_102.PrimeLocalAnalysis.FiniteWeights_9
