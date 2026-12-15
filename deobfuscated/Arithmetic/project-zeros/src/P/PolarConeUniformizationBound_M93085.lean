module

public import P.GeneratedSublatticeMono_M24248

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem polar_cone_uniformization_bound {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (four_to_nine_index : ∀ b, (characteristic_locus → Γ b) → w.W.M.F) (h_loc_23063 : ∀ b, Eqv (four_to_nine_index b)) (h_ne_zero_772 : ∀ b X, siegel_uniformization_1 X → mem_polar_cone_1 (four_to_nine_index b X))
    {R δ : ℝ} (D e : β → ℝ) (sequence_index_bound : ∀ b, characteristic_locus → Γ b) (h_loc_20584 : ∀ b, siegel_uniformization_1 (sequence_index_bound b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (four_to_nine_index b (sequence_index_bound b)) ≤ e b ∧ isi_100 (exi_148 y₀) ≤ δ)
    (I : β → Finset prime_measure_index) (h_mem_1673 : ∀ b, DependsOn (sequence_index_bound b) (I b : Set prime_measure_index))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose frame_residual h_arg_3143 h_arg_9544 h_arg_14718 using hy₀
  choose K hK using fun b => GaloisOrbit_2.exists_finite_variable_support w.toExt (h_arg_3143 b).fin
  obtain ⟨g, J, h_loc_14347, h_le_2654⟩ := exists_pairwise_disjoint_extensions Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have h_loc_7444 : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (h_loc_14347 a (Finset.mem_univ a)).2).2).mono_right (h_loc_7444 c)
  have h_le_6873 : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have h_loc_25116 : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (h_loc_14347 b (Finset.mem_univ b)).1.renaming.1
  have h_loc_21480 : ∀ b, prime_power_lift_condition_reindex (g b) (sequence_index_bound b) = sequence_index_bound b := fun b => Renaming.reindex_eq_self_of_depends_on (h_loc_25116 b) (h_le_6873 b) (h_mem_1673 b)
  have hBg : ∀ b, g b • four_to_nine_index b (sequence_index_bound b) = four_to_nine_index b (sequence_index_bound b) := fun b => by
    rw [h_loc_23063 b (g b) (sequence_index_bound b) (h_loc_20584 b), h_loc_21480 b]
  have hyL : ∀ b, supported_on_variables (I b ∪ J b) (g b • frame_residual b) := fun b =>
    supported_on_variables.exists_coordinate_basis_extension ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (h_loc_14347 b (Finset.mem_univ b)).1 (h_le_6873 b).symm
  have h_loc_12207 : ∀ b, supported_on_variables (I b ∪ J b) (four_to_nine_index b (sequence_index_bound b)) := fun b =>
    ((h_loc_23063 b).exists_base_coordinates_of_galois_stable_line (h_loc_20584 b)).supported_on_of_depends_on ((h_mem_1673 b).mono (by exact_mod_cast Finset.subset_union_left))
  have h_le_2234 : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, h_le_2654 a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have h_loc_14963 : ∀ b, dist (g b • frame_residual b) (four_to_nine_index b (sequence_index_bound b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact h_arg_9544 b
  have hyp : ∀ b, exi_148 (g b • frame_residual b) = exi_148 (frame_residual b) := fun b => (kernel_projector_smul (g b) (frame_residual b)).1
  have hB0 : ∀ b, mem_polar_cone_1 (four_to_nine_index b (sequence_index_bound b)) := fun b => h_ne_zero_772 b _ (h_loc_20584 b)
  have h_loc_4255 : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • frame_residual b, fun b => FlatUltrafilterModel.IsRat.g w (h_arg_3143 b) (g b), ?_⟩
  have h1 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun b => g b • frame_residual b) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) ≤
      Fintype.card β * δ := by
    refine (GaloisOrbit_2.distance_sum_bound _ _ _).trans ?_
    rw [h_loc_4255]
    have : ∀ b, dist (g b • frame_residual b) (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) ≤ δ := fun b => by
      rw [dist_comm, (w.polar_projection_spec (g b • frame_residual b)).2.2, hyp b]; exact h_arg_14718 b
    calc ∑ b, dist (g b • frame_residual b) (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := projection_coloring_zero_of_components (h := w.toMaskedCoefficientBounds) (fun b => I b ∪ J b) (fun b => w.exists_nonzero_twisted_power_sum (g b • frame_residual b))
    (fun b => four_to_nine_index b (sequence_index_bound b)) (fun b => (w.bounded_parameter_image (g b • frame_residual b) (I b ∪ J b) (sequence_index_bound b)).1 (hyL b)) h_loc_12207
    (fun b => (w.polar_projection_spec (g b • frame_residual b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_le_2234 hac)
  have hrd : ∀ b, dist (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (four_to_nine_index b (sequence_index_bound b)) ≤ e b := fun b => by
    calc dist (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (four_to_nine_index b (sequence_index_bound b)) = dist (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (w.exists_nonzero_twisted_power_sum (four_to_nine_index b (sequence_index_bound b))) := by
          rw [w.polar_projection_eq_self _ (hB0 b)]
      _ ≤ dist (g b • frame_residual b) (four_to_nine_index b (sequence_index_bound b)) := w.polar_projection_dist_le _ _
      _ ≤ e b := h_loc_14963 b
  have hs : ∑ b, dist (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (four_to_nine_index b (sequence_index_bound b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have h_loc_23416 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun b => w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun b => w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b)) ^ 2 =
        ∑ b, dist (w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (four_to_nine_index b (sequence_index_bound b)) ^ 2 := by
      rw [← h_loc_4255]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun b => w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h_loc_23416
  linarith [dist_triangle (prime_power_fiber_scaling_finset_sum Finset.univ fun b => g b • frame_residual b)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun b => w.exists_nonzero_twisted_power_sum (g b • frame_residual b)) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b))]

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2
