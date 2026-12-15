module

public import P.SmoothHomogeneousPresentation_M15920
public import P.RelativeDifferentialFamilyBound_M23350
public import P.GaloisWeightBoundOfChain_M80671
public import P.MemRealSliceIff_M14346
public import P.UniformizationOfEncodingBounds_M69489
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem matrix_pairing_comm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  simp only [matrix_family_bilinear_form, dist_comm]
  ring

private theorem chain_of_filtered_submodule (E : BlowupSequenceOpenCover L) {m n s : ℕ} {G : ℕ → PolynomialListBounds L} (hG : E.filtered_submodule_condition m n G)
    (hs : s ≤ n) : E.ProjectiveKobayashiChain m s (G s) := by
  obtain ⟨h0, exists_square_parameter_configuration, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => exists_square_parameter_configuration i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem two_mul_pow_ratio_le_inv_pow {Z : ℝ} (int_109 : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have h_diff : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff]
    exact int_109
  nlinarith

theorem exists_uniform_affine_relation_bound_1 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → SmoothHomogeneousPresentation E m r₁ r₂ F F' → MarkedSubalgebraFamily E m r₁ r₂ t q → MarkedSubalgebraFamily E m r₁ r₂ t q' →
      E.coordinate_extension_condition X →
      ∃ X' : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q' z), E.coordinate_extension_condition X' ∧ E.polynomial_family_statistic F F' t q X ≤ E.polynomial_family_statistic F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_loc_6413⟩ := BlowupSequenceOpenCover.exists_uniform_affine_relation_bounds (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_mem_2328⟩ := BlowupSequenceOpenCover.galois_weight_bound_of_chain (L := L) hH k'
  obtain ⟨c₃, hN⟩ := BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) κ
  obtain ⟨c₄, h_loc_20630⟩ := ArithmeticFamilyBounds_1.relative_differential_family_bound (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, h_loc_17113, hmn, h_linIndep_34, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, hlo_100⟩ := hP
  obtain ⟨-, hq', h_mem_1195⟩ := hP'
  obtain ⟨X', hX', h_le_4758⟩ := h_loc_20630 E h_ne_zero_608 m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have h_mem_1440 : ∀ {n s : ℕ} {G : ℕ → PolynomialListBounds L}, E.filtered_submodule_condition m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.galois_weight_bound_1 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.exists_multiple_of_eigenvalue_mem (G s)) := by
    intro n s G hG hs hn
    have h_ne_zero_1119 : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) h_linIndep_34
    exact BlowupSequenceOpenCover.galois_weight_bound_1.mono le_rfl (hs.trans hn) le_rfl
      (h_mem_2328 E h_loc_11752 m s (G s) hm1 h_loc_17113 hmn h_ne_zero_1119 (chain_of_filtered_submodule E hG hs))
  have h_loc_15316 : ∀ {n s p : ℕ} {G : ℕ → PolynomialListBounds L}, E.filtered_submodule_condition m n G → s ≤ n → SmallRangeSequence E.w E.sc m p →
      E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasures.power_series_condition_of_eigenvalue E (chain_of_filtered_submodule E hG hs), hA⟩
  have h_le_1245 := h_loc_6413 E h_loc_9427 m (r₁ + r₂) (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q q' X X' hι
    (fun z => h_loc_15316 hF (ht z).1 (hlo_100 z)) (fun z => h_loc_15316 hF (ht z).1 (h_mem_1195 z))
    (fun z => h_mem_1440 hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' h_le_4758
  have h_loc_15222 := h_loc_6413 E h_loc_9427 m (r₁ + r₂) (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q q' X X' hι
    (fun z => h_loc_15316 hF' (ht z).2 (hlo_100 z)) (fun z => h_loc_15316 hF' (ht z).2 (h_mem_1195 z))
    (fun z => h_mem_1440 hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' h_le_4758
  have h_loc_20584 : ∀ z, siegel_uniformization_1 (X z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).1 hX).1 z
  have h_loc_6498 : ∀ z, siegel_uniformization_1 (X' z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X')).1 hX').1 z
  have hnA : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S)]
    exact hN E h_loc_13482 m (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X hι (fun z => h_loc_15316 hF (ht z).1 (hlo_100 z)) h_loc_20584
  have hnB : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S)]
    exact hN E h_loc_13482 m (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X' hι (fun z => h_loc_15316 hF' (ht z).2 (h_mem_1195 z)) h_loc_6498
  have h1 := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X'))
  have h2 := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X')) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q' X'))
  rw [matrix_pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X')) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)), matrix_pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X')) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q' X'))] at h2
  have h_diff : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
    positivity
  have e1 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) * dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA h_loc_15222 dist_nonneg (le_trans (matrix_norm_nonneg _) hnA)
  have e2 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q' X')) * dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB h_le_1245 dist_nonneg (le_trans (matrix_norm_nonneg _) hnB)
  have hlo_101 := two_mul_pow_ratio_le_inv_pow (le_trans (by norm_num) E.number_field_measure_eq) κ k
  unfold BlowupSequenceOpenCover.polynomial_family_statistic
  have h_loc_21736 := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end
