module

public import P.ValCombineSlice_M77476
public import P.EncodingSizeCoordinateEstimate_M14988
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem cone_pairing_comm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  simp only [matrix_family_bilinear_form, dist_comm]
  ring

private theorem card_mul_log_top_le_scale (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [BlowupSequenceOpenCover.top]
  rw [htop, Real.log_pow]
  have h_le_110 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_diff).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_lt_1105 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (h_le_110.trans h_loc_24871) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_lt_1105) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_diff.le (by linarith [E.number_field_measure_eq] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem coordinate_extension_family_bound_1 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (Ê : ν → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : characteristic_locus → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → E.coordinate_extension_condition X → siegel_uniformization_1 (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, thi_100 (fun ω => Ê i ω ≠ E.exists_residue_specialization r (X i) ω) ≤ E.sc.τ / 8) → E.ultrafilter_bounded z → isi_100 z ≤ E.Z ^ κ → bou_100 V z →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_loc_6413⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := ArithmeticCounting.witt_affine_coordinate_bound (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr h_loc_9256 h_loc_23210 h_loc_23479 hX h_loc_13789 h_loc_19329 hz hme_111 hzV
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_8271 : E.AffineRelationSystem 7 := hE.mono (le_max_right _ _)
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨sequence_index_bound, h_arg_3114, hres⟩ := WittFiberMeasure.binary_integral_basis_decomposition E r h_loc_14692 Ê V h_loc_13789
  have h_le_3273 : ∀ i, q i ≤ E.top := fun i => by
    rcases (h_loc_23479 i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have h_loc_18674 : ∀ i, E.RelativeDifferentialPointData m r E.top := fun i =>
    ⟨(h_loc_23479 i).1.trans (by exact_mod_cast h_le_3273 i), (h_loc_23479 i).2.1.trans (h_le_3273 i), Or.inr rfl⟩
  have h_loc_11951 : ∀ i, E.EncodingSizeBounds m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h_loc_9256 i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast h_le_3273 i), card_mul_log_top_le_scale E h_loc_8271⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.top_ne_zero_1
  have hXs : E.coordinate_extension_condition (q := fun _ : ν => E.top) sequence_index_bound := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω i => sequence_index_bound i ω) (E' := V) h_arg_3114
  have h_mem_1644 : ∀ i, thi_100 (fun o => E.exists_residue_specialization r (X i) o ≠ E.exists_residue_specialization r (sequence_index_bound i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.exists_residue_specialization r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.exists_residue_specialization r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact h_loc_19329 i
  have hdist := h_loc_6413 E h_loc_9427 m r a q (fun _ => E.top) X sequence_index_bound hν h_loc_9256 h_loc_11951 h_loc_23210 h_loc_23479 h_loc_18674 hX hXs h_mem_1644
  have h_loc_6021 := hST E h_loc_11752 m a (fun _ => E.top) sequence_index_bound V z hν h_loc_11951 h_arg_3114 hz hzV
  have hlip := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error z) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => E.top) sequence_index_bound))
  have h_loc_6445 : isi_100 (E.S.dist_le_of_rare_residue_error z) = isi_100 z := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff.ne'), one_mul]
  have hlo_101 : isi_100 (E.S.dist_le_of_rare_residue_error z) * dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => E.top) sequence_index_bound)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [h_loc_6445, ← hκ]
    exact mul_le_mul hme_111 hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]
      linarith [E.number_field_measure_eq]
    nlinarith
  rw [cone_pairing_comm] at h_loc_6021 ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
