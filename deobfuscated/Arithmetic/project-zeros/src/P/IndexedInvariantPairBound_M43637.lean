module

public import P.ScaledMeasureBound_M81092
public import P.SumCharacterFiberwise_M95385
public import P.PolarConeUniformizationBound_M93085
public import P.EnlargedRadiusScaleBound_M02934
public import P.EquivariantPrimeFamilyBound_M93714
public import P.ExistsWeightedFiberApproximation_M92514
public import P.ZeroBoundedAndMemPolar_M79256
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indexed_invariant_pair_bound (w : FlatUltrafilterModel L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : RationalUltrascale} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.scaled_measure_family sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (blo_104 : ∀ b, scaled_measure_bound w (J b) R (D b) ε) :
    scaled_measure_bound w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.extension_set_of_finset * Fintype.card β * R + 1)
      (∑ b, D b + w.extension_set_of_finset * sc.T ^ 3) (4 * w.extension_set_of_finset * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  obtain ⟨h_loc_20584, hXI⟩ := (joint_iff_marginals_and_independence (E := X)).mp hX
  let logarithmic_error_bound_1 : (∀ p : (Σ b, σ b), mem_of_coordinate_extension w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, mem_of_coordinate_extension w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let NaturalMatrixEmbedding : ∀ b, characteristic_locus → ∀ α : σ b, mem_of_coordinate_extension w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have h_mem_1589 : siegel_uniformization_1 fun o (b : β) => NaturalMatrixEmbedding b o := FiniteMeasureModels.siegel_uniformization_comp_equiv hX logarithmic_error_bound_1
  obtain ⟨h_loc_22855, h_loc_16511⟩ := (joint_iff_marginals_and_independence (E := NaturalMatrixEmbedding)).mp h_mem_1589
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation (∀ α : σ b, mem_of_coordinate_extension w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := blo_104 b (fun α ω => E ω α) hE
    exact le_trans (Ext.lie_word_height_nonneg _ hy.fin) hy.ht
  let four_to_nine_index : ∀ b, (characteristic_locus → ∀ α : σ b, mem_of_coordinate_extension w.D (q b α)) → w.W.M.F := fun b E =>
    w.joint_coordinate_element (J b) fun α ω => E ω α
  have h_loc_23063 : ∀ b, Eqv (four_to_nine_index b) := by
    intro b g' E hE
    show g' • prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    show g' • prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [smul_finset_sum_character_1]
    congr 1
    funext τ'
    exact (FlatUltrafilterModel.EquivariantApproximation.equivariant_filtration_assignment_of_approx w (J b α τ').toEquivariantApproximation).eqv g' (fun ω => E ω α)
      (((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).mp hE).1 α)
  have h_ne_zero_772 : ∀ b E, siegel_uniformization_1 E → mem_polar_cone_1 (four_to_nine_index b E) := fun b E hE =>
    (FlatUltrafilterModel.joint_coordinate_bounded_and_polar w (J b) (fun α ω => E ω α)
      fun α => ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.joint_coordinate_element (fun p : (Σ b, σ b) => J p.1 p.2) X = prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (NaturalMatrixEmbedding b) := by
    haveI : w.W.IsDense := w.toExt.is_dense_of_hypotheses
    have center_eq_comap_1 := FlatUltrafilterModel.joint_coordinate_bounded_and_polar w (fun p : (Σ b, σ b) => J p.1 p.2) X h_loc_20584
    obtain ⟨is_admissible_complex_vector, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hXI (x := fun p => w.coordinate_measure (J p.1 p.2) (X p))
      fun p => ⟨(center_eq_comap_1.1 p).2, (center_eq_comap_1.1 p).1⟩
    exact LogarithmicEstimates_2.sum_character_fiberwise hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with h_loc_3361 | hNe
  ·
    have h0 : w.joint_coordinate_element (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold FlatUltrafilterModel.joint_coordinate_element
      rw [Finset.univ_eq_empty, sum_empty_eq_zero]
    refine ⟨0, (Ext.IsRat.exists_bounded_local_ideal_expansion (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have h_le_5839 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h_le_3066 : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]; nlinarith
  have h_le_2812 : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [h_arg_13908]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact h_le_3066
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := h_loc_16511.exists_reindex_disjoint_dependencies
  let sequence_index_bound : ∀ b, characteristic_locus → ∀ α : σ b, mem_of_coordinate_extension w.D (q b α) := fun b => prime_power_lift_condition_reindex g (NaturalMatrixEmbedding b)
  have h_loc_4388 : ∀ b, siegel_uniformization_1 (sequence_index_bound b) := fun b => (h_loc_22855 b).prime_power_lift_condition_reindex g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.extension_set_of_finset * R) (D b + w.extension_set_of_finset * R * Real.log (2 * R / δ)) ∧
      dist y₀ (four_to_nine_index b (sequence_index_bound b)) ≤ (w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ isi_100 (exi_148 y₀) ≤ δ :=
    fun b => GaloisSubobjectMeasure.extension_log_error_le w (h_ne_zero_772 b _ (h_loc_4388 b))
      (blo_104 b (fun α ω => sequence_index_bound b ω α) (h_loc_4388 b)) hR hδ hδ1
  obtain ⟨y, hyR, h_loc_14963⟩ := LogarithmicEstimates_2.polar_cone_uniformization_bound w four_to_nine_index h_loc_23063 h_ne_zero_772
    (fun b => D b + w.extension_set_of_finset * R * Real.log (2 * R / δ))
    (fun b => (w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) + δ) sequence_index_bound h_loc_4388 hy₀ I hIn hId
  set LieRepresentationData : ℝ := w.extension_set_of_finset * R + 2 * δ - 2 with h_arg_5149
  have h_le_4187 : 1 ≤ LieRepresentationData := by rw [h_arg_5149]; nlinarith
  have key : ∀ b, ∃ rational_matrix_bound_of_similitude : w.W.M.F, w.type_a_weight_parity_condition rational_matrix_bound_of_similitude ∧ scale_radius_condition_1 rational_matrix_bound_of_similitude δ (LieRepresentationData + 2) ∧
      w.height_1 rational_matrix_bound_of_similitude ≤ D b + w.extension_set_of_finset * R * Real.log (2 * R / δ) ∧ dist rational_matrix_bound_of_similitude (y b) ≤ 2 * δ ∧ |rational_matrix_bound_of_similitude.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
    intro b
    obtain ⟨rational_matrix_bound_of_similitude, h1, h2, h3, h4, h5⟩ := (hyR b).modular_transition hδ (R' := LieRepresentationData + 2) (by rw [h_arg_5149]; linarith)
    exact ⟨rational_matrix_bound_of_similitude, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (LieRepresentationData + 2) with h_loc_17124
  have h_loc_10758 := fold_add_parity_and_radius w hδ hδ1 h_le_4187 (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = prime_power_fiber_scaling_finset_sum Finset.univ qq := rfl
  rw [hbq, hlen] at h_loc_10758
  obtain ⟨hfin, h_loc_2841, h_arg_4326⟩ := h_loc_10758
  have hm := h_loc_2841 hne'
  have hr : PrimeLocalAnalysis.filtration_level_condition (prime_power_fiber_scaling_finset_sum Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have h_loc_21451 : |(prime_power_fiber_scaling_finset_sum Finset.univ qq).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * Fintype.card β * δ := by
    rw [show (prime_power_fiber_scaling_finset_sum Finset.univ qq).mul_volume_ball_le_lintegral_of_circle_average = ∑ b, (qq b).mul_volume_ball_le_lintegral_of_circle_average from projection_weighted_sum_eq_zero (h := w.toMaskedCoefficientBounds) _ _]
    calc |∑ b, (qq b).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ b, |(qq b).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let finset_spec : w.LocalDivisorSpaces := ⟨∅, fun _ => ProjectiveKobayashiChain.o, fun p => (w.exists_alg_closed_valuation_extension p).map_origin_eq_zero⟩
  have h_lt_557 : ∀ z : w.W.M.F, w.local_divisor_weight finset_spec z = w.height_1 z := fun z => by simp [MaskedCoefficientBounds.local_divisor_weight, finset_spec]
  have h_loc_19600 : w.height_1 (prime_power_fiber_scaling_finset_sum Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.extension_set_of_finset * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.extension_set_of_finset * S * Real.log (2 * S / δ)) := by
    have h := h_arg_4326 finset_spec
    rw [hsum] at h
    simp only [h_lt_557] at h
    have h2 : ∑ b, w.height_1 (qq b) ≤ ∑ b, (D b + w.extension_set_of_finset * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.extension_set_of_finset * R + 2 * δ) := by rw [h_loc_17124, h_arg_5149]; ring
  have h_loc_1826 := LogarithmicEstimates_2.enlarged_radius_scale_bound h_loc_22210 hc extension_size_le hR h_le_5839 hRT h_arg_13908 hS'
  have wed_100 := Ext.IsRat.exists_maximal_ideal_of_valuation hfin hr
  refine ⟨g⁻¹ • (prime_power_fiber_scaling_finset_sum Finset.univ qq).exists_maximal_ideal_of_valuation, FlatUltrafilterModel.IsRat.g w (wed_100.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.extension_set_of_finset * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.extension_set_of_finset * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • prime_power_fiber_scaling_finset_sum Finset.univ (fun b => four_to_nine_index b (NaturalMatrixEmbedding b)) = prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b) := by
      rw [smul_finset_sum_character_1]
      congr 1
      funext b
      exact h_loc_23063 b g (NaturalMatrixEmbedding b) (h_loc_22855 b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have h_loc_14388 : dist (prime_power_fiber_scaling_finset_sum Finset.univ qq) (prime_power_fiber_scaling_finset_sum Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (prime_power_fiber_scaling_finset_sum Finset.univ qq) (prime_power_fiber_scaling_finset_sum Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := dist_finset_sum_le_sum_dist_1 _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h_mem_2130 : dist (prime_power_fiber_scaling_finset_sum Finset.univ qq).exists_maximal_ideal_of_valuation (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b)) ≤
        √(∑ b, ((w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (prime_power_fiber_scaling_finset_sum Finset.univ qq).exists_maximal_ideal_of_valuation (prime_power_fiber_scaling_finset_sum Finset.univ qq)
        (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b))
      have h2 := dist_triangle (prime_power_fiber_scaling_finset_sum Finset.univ qq) (prime_power_fiber_scaling_finset_sum Finset.univ y)
        (prime_power_fiber_scaling_finset_sum Finset.univ fun b => four_to_nine_index b (sequence_index_bound b))
      have h3 : dist (prime_power_fiber_scaling_finset_sum Finset.univ qq).exists_maximal_ideal_of_valuation (prime_power_fiber_scaling_finset_sum Finset.univ qq) = |(prime_power_fiber_scaling_finset_sum Finset.univ qq).mul_volume_ball_le_lintegral_of_circle_average| :=
        dist_projection_eq_abs (h := w.toMaskedCoefficientBounds) _
      linarith
    have hsq : ∑ b, ((w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.extension_set_of_finset + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have bounded_field_representation_one : ∀ b, ((w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.extension_set_of_finset + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.extension_set_of_finset + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.extension_set_of_finset + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.extension_set_of_finset + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => bounded_field_representation_one b
        _ = 2 * (w.extension_set_of_finset + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have hlo_101 := LogarithmicEstimates_2.paired_coordinate_error_bound h_loc_22210 hc hε hK1 (Nat.cast_nonneg _) h_le_3066 h_arg_13908
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
