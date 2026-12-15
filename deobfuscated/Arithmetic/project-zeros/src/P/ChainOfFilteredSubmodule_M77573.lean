module

public import P.SmoothHomogeneousPresentation_M15920
public import P.LocalSizeAddLe_M12783
public import P.MemRealSliceIff_M14346
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace WittPolynomialBounds

theorem chain_of_filtered_submodule (E : BlowupSequenceOpenCover L) {m r i : ℕ} {G : ℕ → PolynomialListBounds L} (hG : E.filtered_submodule_condition m r G) (hi : i ≤ r) :
    E.ProjectiveKobayashiChain m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem encoding_size_of_polynomial (E : BlowupSequenceOpenCover L) {m r i q : ℕ} {G : ℕ → PolynomialListBounds L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (h_loc_17113 : (m : ℝ) ≤ E.Z) (hG : E.filtered_submodule_condition m r G) (hi : i ≤ r) (hq : SmallRangeSequence E.w E.sc m q) :
    E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (G i)) q :=
  ⟨hm, hmn, h_loc_17113, NumberFieldMeasures.power_series_condition_of_eigenvalue E (chain_of_filtered_submodule E hG hi), hq⟩

end WittPolynomialBounds

theorem bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L), SmoothHomogeneousPresentation E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → MarkedSubalgebraFamily E m r₁ r₂ t q → E.coordinate_extension_condition X →
        E.polynomial_family_statistic F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := NumberFieldIntegration_1.encoding_size_bounds_family (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have h_loc_8809 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) := fun z =>
    WittPolynomialBounds.encoding_size_of_polynomial E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have h_loc_23354 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) := fun z =>
    WittPolynomialBounds.encoding_size_of_polynomial E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X h_loc_8809 hX
  have h2 := hc E hE m (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X h_loc_23354 hX
  have h_lt_1098 : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold BlowupSequenceOpenCover.polynomial_family_statistic
  calc matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X))
      ≤ |matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X))
          (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) *
          isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) := abs_bilinear_form_le_1 _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold isi_100; exact dist_nonneg) (mul_nonneg h_lt_1098 (abs_nonneg _))

theorem polynomial_family_statistic_empty (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → PolynomialListBounds L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) :
    E.polynomial_family_statistic F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → galois_weight_type L, isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) = 0 := fun a => by
    rw [EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value]
    simp [BlowupSequenceOpenCover.residue_family_element, hu, prime_power_fiber_scaling_finset_sum, isi_100]
  unfold BlowupSequenceOpenCover.polynomial_family_statistic
  have h := abs_bilinear_form_le_1 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end
