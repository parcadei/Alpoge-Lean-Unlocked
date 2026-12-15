module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisWeightBoundOfChain_M80671
public import P.MemRealSliceIff_M14346
public import P.OneLeLowerScale_M82776
public import P.DistinctCoordinateModuliAux_M66157
public import P.CoordinateResidueFamily_M21851
public import P.ExistsQuarticDuplicationMatrix_M45470

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_annihilator_mod_principal (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => (1 : 𝓞 L) * E.w.conjugate_integer_family 1 (X y) o)))) ≤
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := DirectSumLogBound.exists_quartic_duplication_matrix (L := L) κ k
  obtain ⟨c₂, h_mem_2328⟩ := galois_weight_bound_of_chain (L := L) hH k'
  obtain ⟨c₄, hA⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 h_loc_17113 hmn hr hch h_loc_9530 _ hxy htx h_loc_18247 hle hQ
    hS hS2 integral_polynomial_data_1 h_loc_6467 hqz hadm blo_104 _ _ _ h_le_4490 _
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (le_max_right _ _)
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.five_le_of_matrix_bound
    show 1 < (E.p.1.P : ℕ)
    omega
  have twisted_real_part_cosine_bound : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have h_le_2180 : ∀ l, l ≤ r₁ → E.ProjectiveKobayashiChain m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have h_le_7808 : ∀ l, l ≤ r₂ → E.ProjectiveKobayashiChain m l (F' l) := fun l hl =>
    ⟨F', ⟨h_loc_9530.1, fun i' hi' => h_loc_9530.2.1 i' (by omega), fun i' hi' => h_loc_9530.2.2 i' (by omega)⟩, rfl⟩
  have h_le_7888 : ∀ l, l ≤ r₁ → E.galois_weight_bound_1 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.exists_multiple_of_eigenvalue_mem (F l)) := fun l hl =>
    galois_weight_bound_1.mono le_rfl (by omega) le_rfl (h_mem_2328 E h_loc_11752 m l (F l) hm1 h_loc_17113 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_le_2180 l hl))
  have h_le_6411 : ∀ l, l ≤ r₂ → E.galois_weight_bound_1 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.exists_multiple_of_eigenvalue_mem (F' l)) := fun l hl =>
    galois_weight_bound_1.mono le_rfl (by omega) le_rfl (h_mem_2328 E h_loc_11752 m l (F' l) hm1 h_loc_17113 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_le_7808 l hl))
  have h_le_1223 : ∀ l, l ≤ r₁ → ∀ n, SmallRangeSequence E.w E.sc m n → E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasures.power_series_condition_of_eigenvalue E (h_le_2180 l hl), hn⟩
  have h_le_249 : ∀ l, l ≤ r₂ → ∀ n, SmallRangeSequence E.w E.sc m n → E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasures.power_series_condition_of_eigenvalue E (h_le_7808 l hl), hn⟩
  have hAx : SmallRangeSequence E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← h_loc_6467]
    exact hadm x
  have h_loc_19519 : SmallRangeSequence E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have h_loc_7099 : ∀ z : pair_index_type x y, SmallRangeSequence E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have matrix_differential_eq : SmallRangeSequence E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_ne_zero_608 m (r₁ + r₂) _ hm1 h_loc_17113 hmn hr integral_polynomial_data_1
  have h_loc_8519 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) := fun z => h_le_1223 _ (hle z).1 _ (hadm z)
  have h_loc_3963 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) := fun z => h_le_249 _ (hle z).2 _ (hadm z)
  have h_loc_13132 : ∀ z, E.EncodingSizeBounds m (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [transform_galois_weights]
    split_ifs
    · exact h_le_249 _ (hle y).2 _ (hadm z)
    · exact h_le_249 _ (hle x).2 _ (hadm z)
    · exact h_le_249 _ (hle z).2 _ (hadm z)
  have exists_root_action_scalar := WittRootMeasure.coordinate_residue_family E hxy (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) m q X h_loc_6467 hqz blo_104 h_loc_8519
  have grading_compatibility_of_conjugation := AdelicMeasure_2.encoding_size_coordinate_estimate E hxy (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) m q X
    (Function.update X x (E.w.galois_translate 1 (X x) fun o => (1 : 𝓞 L) * E.w.conjugate_integer_family 1 (X y) o)) h_loc_6467 hqz blo_104 h_loc_3963
    (by
      rw [Function.update_self]
      exact AdelicMeasure_2.translate_one_eq_add_residues E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have h_le_516 := WittRootMeasure.coordinate_residue_family E hxy (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) m q X h_loc_6467 hqz blo_104
    h_loc_13132
  have hsx : transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y x = E.exists_multiple_of_eigenvalue_mem (F' (t y).2) := by simp [transform_galois_weights]
  have hsy : transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y y = E.exists_multiple_of_eigenvalue_mem (F' (t x).2) := by simp [transform_galois_weights, hyx]
  have log_height_le_of_size_bound : (fun z : pair_index_type x y => transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y z.1) =
      fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z.1).2) := by
    funext z
    simp [transform_galois_weights, z.2.1, z.2.2]
  rw [hsx, hsy, log_height_le_of_size_bound] at h_le_516
  rw [exists_root_action_scalar, grading_compatibility_of_conjugation, h_le_516]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_loc_18247]
  have hs : ∀ τ₀ k₀ μ, E.exists_multiple_of_eigenvalue_mem (F' (t y).2) τ₀ k₀ μ ≤ E.exists_multiple_of_eigenvalue_mem (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => AdelicMeasure_2.witt_list_bound_mono E (fun τ₁ j₃ => by
      rw [h_le_4490]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_loc_9427 m (r₁ + r₂) e (E.exists_multiple_of_eigenvalue_mem (F (t x).1)) (E.exists_multiple_of_eigenvalue_mem (F (t y).1)) (E.exists_multiple_of_eigenvalue_mem (F' (t x).2))
    (E.exists_multiple_of_eigenvalue_mem (F' (t y).2)) (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z.1).1)) (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z.1).2)) (AdelicMeasure_2.cast_coordinate_family h_loc_6467 (X x))
    (AdelicMeasure_2.cast_coordinate_family (hqz y hxy.symm) (X y)) (fun z => AdelicMeasure_2.cast_coordinate_family (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr twisted_real_part_cosine_bound hs
    (h_le_1223 _ (hle x).1 _ hAx) (h_le_1223 _ (hle y).1 _ h_loc_19519) (h_le_1223 _ (hle y).1 _ matrix_differential_eq)
    (h_le_249 _ (hle y).2 _ h_loc_19519) (h_le_249 _ (hle y).2 _ hAx) (h_le_249 _ (hle x).2 _ h_loc_19519)
    (h_le_249 _ (hle x).2 _ hAx) (h_le_249 _ (hle x).2 _ matrix_differential_eq)
    (fun z => h_le_1223 _ (hle z.1).1 _ (h_loc_7099 z)) (fun z => h_le_249 _ (hle z.1).2 _ (h_loc_7099 z))
    (h_le_7888 _ (hle x).1) (h_le_7888 _ (hle y).1) (h_le_6411 _ (hle y).2) (h_le_6411 _ (hle x).2)
    (fun z => h_le_7888 _ (hle z.1).1) (fun z => h_le_6411 _ (hle z.1).2) hS hS2 integral_polynomial_data_1
    (AdelicMeasure_2.distinct_coordinate_moduli_aux E hxy q X h_loc_6467 hqz blo_104)
  exact hfin

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3

end
