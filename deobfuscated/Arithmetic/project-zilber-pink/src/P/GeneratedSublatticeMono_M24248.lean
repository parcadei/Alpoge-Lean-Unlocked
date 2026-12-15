module
public import P.ProjectionZeroImp_M71341
public import P.ExistsWeightedFiberApproximation_M92514
public import P.PolarConeSmulAdd_M19620
public import P.EmbeddingComparisonOfLocalBounds_M73990
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.DistLeOfObservableFamilyClose_M80661
public import P.FinsetSumCharacterCongr_M50030
public import P.ExistsPairwiseDisjointExtensions_M52177
public import P.ProjectionColoringZeroOfComponents_M05730

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisOrbit_2

theorem generated_sublattice_mono_1 {R : Type} [CommRing R] {M : int_102 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) : int_102.GeneratedSublattice 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem exists_finite_variable_support (h : Ext L) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) : ∃ I : Finset prime_measure_index, supported_on_variables I y := by
  classical
  let f : h.W.M.Sub Unit → Finset prime_measure_index := fun S =>
    if hS : h.W.GeneratedSublattice S then (eventual_residue_model_bound (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, residue_model_supported_on_variables fun t => Fin_101.mem_divisor_data_of_generated ?_⟩
  have hw : h.W.GeneratedSublattice (y.step t) := hy.2 t
  have hf : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (eventual_residue_model_bound (W := h.W) hw).choose_spec
  exact generated_sublattice_mono_1 (residue_model_set_mono (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem kernel_projectors_orthogonal (h : Ext L) {a : h.W.M.F} (ha : mem_polar_cone_1 a) (c : h.W.M.F) : matrix_family_bilinear_form (exi_148 a) (exi_148 c) = 0 := by
  rw [← h.bilinear_form_projector a (exi_148 c) (h.kernel_projector_properties c c 0 1).1]
  exact (h.mem_polar_cone_iff_pairing_eq_zero a).1 ha _ (h.kernel_projector_properties c c 0 1).1

theorem dist_add_le (h : Ext L) {I J : Finset prime_measure_index} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') (hu : supported_on_variables J u) (hu' : supported_on_variables J u') (hN : mem_polar_cone_1 x) (hN' : mem_polar_cone_1 x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.embedding_comparison_of_local_bounds I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.embedding_comparison_of_local_bounds I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have spe_100 := (h.embedding_comparison_of_local_bounds I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [kernel_projectors_orthogonal h hN, kernel_projectors_orthogonal h hN', add_zero] at e1 e2 spe_100
  rw [dist_sq_eq_symm_integral (x ⊞₂ u), dist_sq_eq_symm_integral x x', dist_sq_eq_symm_integral u u', ← pairing_self_eq_norm_sq (x ⊞₂ u), ← pairing_self_eq_norm_sq (x' ⊞₂ u'),
    ← pairing_self_eq_norm_sq x, ← pairing_self_eq_norm_sq x', ← pairing_self_eq_norm_sq u, ← pairing_self_eq_norm_sq u', e1, e2, spe_100]
  ring

theorem distance_sum_bound {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

end GaloisOrbit_2

theorem projection_coloring_zero_of_components {h : MaskedCoefficientBounds L} {σ : Type} [DecidableEq σ] (BranchedFiberData : σ → Finset prime_measure_index) (y b : σ → h.W.M.F)
    (hy : ∀ k, supported_on_variables (BranchedFiberData k) (y k)) (hb : ∀ k, supported_on_variables (BranchedFiberData k) (b k)) (hy0 : ∀ k, mem_polar_cone_1 (y k))
    (analytic_polynomial_condition_of_special_linear : ∀ k, mem_polar_cone_1 (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (BranchedFiberData a) (BranchedFiberData c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (BranchedFiberData j) (l.toFinset.biUnion BranchedFiberData) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, supported_on_variables (BranchedFiberData k) (u k)) →
        supported_on_variables (l.toFinset.biUnion BranchedFiberData) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      com_125.list_sum_mem_1 (supported_box_cone_and_closed _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem BranchedFiberData (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact GaloisOrbit_2.dist_add_le h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (analytic_polynomial_condition_of_special_linear j)

variable (w : FlatUltrafilterModel L)

theorem exists_rational_uniform_approximation {Γ h_arg_513 : Type} [Fintype Γ] [Fintype h_arg_513] (four_to_nine_index : (characteristic_locus → Γ) → w.W.M.F) (h_loc_23063 : Eqv four_to_nine_index)
    (h_ne_zero_772 : ∀ X, siegel_uniformization_1 X → mem_polar_cone_1 (four_to_nine_index X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, siegel_uniformization_1 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (four_to_nine_index X) ≤ ε' ∧ isi_100 (exi_148 y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (sequence_index_bound : Fin N → characteristic_locus → Γ) (h_loc_7291 : Fin N → characteristic_locus → h_arg_513)
    (hU : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω))
    (I : Fin N → Finset prime_measure_index) (hIn : ∀ i, DependsOn (exi_114 (sequence_index_bound i) (h_loc_7291 i)) (I i : Set prime_measure_index))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (four_to_nine_index (sequence_index_bound i)) ≤ ε') ∧
      (∀ i, isi_100 (exi_148 (y i)) ≤ δ) ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, mem_polar_cone_1 u → bou_100 (exi_114 (sequence_index_bound j) (h_loc_7291 j)) u → matrix_family_bilinear_form (y i) u = 0 := by
  classical
  obtain ⟨h_loc_24473, -⟩ := (joint_iff_marginals_and_independence (E := fun i => exi_114 (sequence_index_bound i) (h_loc_7291 i))).mp hU
  have h_loc_20584 : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := fun i => (uniform_pair_iff.mp (h_loc_24473 i)).1
  have h_mem_1673 : ∀ i, DependsOn (sequence_index_bound i) (I i : Set prime_measure_index) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose frame_residual h_arg_3143 h_arg_9544 h_arg_14718 using fun i => hy₀ (sequence_index_bound i) (h_loc_20584 i)
  choose K hK using fun i => GaloisOrbit_2.exists_finite_variable_support w.toExt (h_arg_3143 i).fin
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
  have hyp : ∀ i, exi_148 (g i • frame_residual i) = exi_148 (frame_residual i) := fun i => (kernel_projector_smul (g i) (frame_residual i)).1
  have hB0 : ∀ i, mem_polar_cone_1 (four_to_nine_index (sequence_index_bound i)) := fun i => h_ne_zero_772 _ (h_loc_20584 i)
  have h_loc_4255 : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • frame_residual i, fun i => FlatUltrafilterModel.IsRat.g w (h_arg_3143 i) (g i), h_loc_14963, fun i => (hyp i) ▸ h_arg_14718 i, ?_, ?_⟩
  · have h1 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => g i • frame_residual i) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) ≤
        N * δ := by
      refine (GaloisOrbit_2.distance_sum_bound _ _ _).trans ?_
      rw [h_loc_4255]
      have : ∀ i, dist (g i • frame_residual i) (w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) ≤ δ := fun i => by
        rw [dist_comm, (w.polar_projection_spec (g i • frame_residual i)).2.2, hyp i]; exact h_arg_14718 i
      calc ∑ i, dist (g i • frame_residual i) (w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := projection_coloring_zero_of_components (h := w.toMaskedCoefficientBounds) (fun i => I i ∪ J i) (fun i => w.exists_nonzero_twisted_power_sum (g i • frame_residual i))
      (fun i => four_to_nine_index (sequence_index_bound i)) (fun i => (w.bounded_parameter_image (g i • frame_residual i) (I i ∪ J i) (sequence_index_bound i)).1 (hyL i)) h_loc_12207
      (fun i => (w.polar_projection_spec (g i • frame_residual i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_le_2234 hac)
    have hrd : ∀ i, dist (w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (four_to_nine_index (sequence_index_bound i)) ≤ ε' := fun i => by
      calc dist (w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (four_to_nine_index (sequence_index_bound i)) = dist (w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (w.exists_nonzero_twisted_power_sum (four_to_nine_index (sequence_index_bound i))) := by
            rw [w.polar_projection_eq_self _ (hB0 i)]
        _ ≤ dist (g i • frame_residual i) (four_to_nine_index (sequence_index_bound i)) := w.polar_projection_dist_le _ _
        _ ≤ ε' := h_loc_14963 i
    have hs : (Finset.univ.toList.map fun k => dist (w.exists_nonzero_twisted_power_sum (g k • frame_residual k)) (four_to_nine_index (sequence_index_bound k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [h_loc_4255]
      calc ∑ i, dist (w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (four_to_nine_index (sequence_index_bound i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_loc_14963 ⟨0, hN⟩)
    have h_loc_23416 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' h_loc_23416 (by positivity) |>.2
    linarith [dist_triangle (prime_power_fiber_scaling_finset_sum Finset.univ fun i => g i • frame_residual i)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_nonzero_twisted_power_sum (g i • frame_residual i)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i))]
  · intro i j hij u hu hfix
    have h_loc_15828 : supported_on_variables (I j) u := hfix.supported_on_of_depends_on (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (h_le_2234 hij).mono_right Finset.subset_union_left
    rw [(w.embedding_comparison_of_local_bounds (I i ∪ J i) (I j) hd (g i • frame_residual i) 0 u 0 (hyL i) (supported_box_cone_and_closed _).1.zero h_loc_15828
      (supported_box_cone_and_closed _).1.zero).2.1, matrix_family_pairing_comm (exi_148 (g i • frame_residual i)) (exi_148 u)]
    exact GaloisOrbit_2.kernel_projectors_orthogonal w.toExt hu _

end com_125.Field.Quantitative_1
