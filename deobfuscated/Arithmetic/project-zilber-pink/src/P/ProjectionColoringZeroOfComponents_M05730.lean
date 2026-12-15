module

public import P.ProjectionZeroImp_M08508
public import P.ExistsWeightedFiberApproximation_M11466
public import P.DistLeOfObservableFamilyClose_M80661
public import P.FinsetSumCharacterCongr_M50030
public import P.ExistsPairwiseDisjointExtensions_M52177

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

theorem list_sum_mem_1 {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : Set X} (hK : BoxCone K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem projection_coloring_zero_of_components {A : DenseRationalPlaceSystem} {σ : Type} [DecidableEq σ] (L : σ → Finset prime_measure_index) (y b : σ → A.M.F)
    (hy : ∀ k, supported_on_variables (L k) (y k)) (hb : ∀ k, supported_on_variables (L k) (b k)) (hy0 : ∀ k, (y k).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (analytic_polynomial_condition_of_special_linear : ∀ k, (b k).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, supported_on_variables (L k) (u k)) →
        (FilteredNilpotentGenerators.extract_weighted_indices (L j)).uniform_polynomial_criterion A.toNormalizedMeasureAction ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show finite_prime_integrable_all_steps _ (L j) ((1 : residue_coordinate_space)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact supported_on_variables.exists_common_exceptional_integer (list_sum_mem_1 (supported_box_cone_and_closed _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : BoxCone {x : A.M.F | supported_on_variables (L j) x ∧ x.mul_volume_ball_le_lintegral_of_circle_average = 0} :=
      ⟨⟨(supported_box_cone_and_closed _).1.zero, Mri_100.projection_eq_zero_of_galois⟩, fun c u hu => ⟨(supported_box_cone_and_closed _).1.smul c u hu.1, by
        rw [Mri_100.residue_weight_eq_succ, hu.2, mul_zero]⟩, fun u hu v wed_100 => ⟨(supported_box_cone_and_closed _).1.box u hu.1 v wed_100.1, by
        rw [Mri_100.filtration_sum_projection, hu.2, wed_100.2, add_zero]⟩⟩
    have h := (dist_sum_sq_eq_of_box_cone (B := FilteredNilpotentGenerators.extract_weighted_indices (L j)) hK (fun x hx => ⟨mem_polar_cone_of_action_eq_zero hx.2, PrimeIndexedMeasures.eval_condition_iff_supported.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, analytic_polynomial_condition_of_special_linear j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : FlatUltrafilterModel)

theorem exists_rational_uniform_approximation {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (four_to_nine_index : (characteristic_locus → Γ) → w.A.M.F) (h_loc_23063 : Eqv four_to_nine_index)
    (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → (four_to_nine_index X).mul_volume_ball_le_lintegral_of_circle_average = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω))
    (I : Fin N → Finset prime_measure_index) (hIn : ∀ i, DependsOn (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (I i : Set prime_measure_index))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (four_to_nine_index (sequence_index_bound i)) ≤ ε') ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, bou_100 (exi_114 (sequence_index_bound j) (h_loc_7291 j)) u → matrix_family_bilinear_form (y i) u = 0 := by
  classical
  obtain ⟨h_loc_24473, -⟩ := (joint_iff_marginals_and_independence (E := fun i => exi_114 (sequence_index_bound i) (h_loc_7291 i))).mp hU
  have h_loc_20584 : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := fun i => (uniform_pair_iff.mp (h_loc_24473 i)).1
  have h_mem_1673 : ∀ i, DependsOn (sequence_index_bound i) (I i : Set prime_measure_index) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose frame_residual h_arg_3143 h_arg_9544 using fun i => hy₀ (sequence_index_bound i) (h_loc_20584 i)
  choose K hK using fun i => exists_finite_variable_support (h_arg_3143 i).fin
  obtain ⟨g, J, h_loc_14347, h_le_2654⟩ := exists_pairwise_disjoint_extensions Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have h_loc_7444 : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (h_loc_14347 i (Finset.mem_univ i)).2).2).mono_right (h_loc_7444 j)
  have h_le_6873 : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have h_loc_25116 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (h_loc_14347 i (Finset.mem_univ i)).1.renaming.1
  have h_loc_21480 : ∀ i, prime_power_lift_condition_reindex (g i) (sequence_index_bound i) = sequence_index_bound i := fun i => Renaming.reindex_eq_self_of_depends_on (h_loc_25116 i) (h_le_6873 i) (h_mem_1673 i)
  have hBg : ∀ i, g i • four_to_nine_index (sequence_index_bound i) = four_to_nine_index (sequence_index_bound i) := fun i => by rw [h_loc_23063 (g i) (sequence_index_bound i) (h_loc_20584 i), h_loc_21480 i]
  have hyL : ∀ i, supported_on_variables (I i ∪ J i) (g i • frame_residual i) := fun i =>
    supported_on_variables.exists_coordinate_basis_extension ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (h_loc_14347 i (Finset.mem_univ i)).1 (h_le_6873 i).symm
  have h_loc_12207 : ∀ i, supported_on_variables (I i ∪ J i) (four_to_nine_index (sequence_index_bound i)) := fun i =>
    (h_loc_23063.exists_base_coordinates_of_galois_stable_line (h_loc_20584 i)).supported_on_of_depends_on ((h_mem_1673 i).mono (by exact_mod_cast Finset.subset_union_left))
  have h_le_2234 : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, h_le_2654 i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have h_loc_14963 : ∀ i, dist (g i • frame_residual i) (four_to_nine_index (sequence_index_bound i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact h_arg_9544 i
  refine ⟨fun i => g i • frame_residual i, fun i => IsRat.g w.exists_bihomogeneous_coordinates (h_arg_3143 i) (g i), h_loc_14963, ?_, ?_⟩
  · have hsq := projection_coloring_zero_of_components (fun i => I i ∪ J i) (fun i => g i • frame_residual i) (fun i => four_to_nine_index (sequence_index_bound i)) hyL h_loc_12207
      (fun i => (IsRat.g w.exists_bihomogeneous_coordinates (h_arg_3143 i) (g i)).mean) (fun i => h_ne_zero_772 _ (h_loc_20584 i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_le_2234 hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • frame_residual k) (four_to_nine_index (sequence_index_bound k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • frame_residual k) (four_to_nine_index (sequence_index_bound k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (h_loc_14963 i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_loc_14963 ⟨0, hN⟩)
    have h2 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => g i • frame_residual i) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => g i • frame_residual i) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact bilinear_eq_zero_of_disjoint_support ((h_le_2234 hij).mono_right Finset.subset_union_left) (mem_polar_cone_of_action_eq_zero (IsRat.g w.exists_bihomogeneous_coordinates (h_arg_3143 i) (g i)).mean)
      (hyL i) (hu.supported_on_of_depends_on (hIn j))

end com_125
