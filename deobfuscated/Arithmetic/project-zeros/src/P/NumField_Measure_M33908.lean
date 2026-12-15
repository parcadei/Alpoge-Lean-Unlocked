module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.EighthRootDecay_M53391
public import P.PairingEstimateOfApproximation_M86767
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X →
      E.polynomial_family_statistic F F' t q X ≤
        E.polynomial_family_statistic F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := exists_witt_root_polynomial_exponent hH κ k
  obtain ⟨c₂, h₂⟩ := witt_root_list_uniform_bound hH κ k
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1
    h_loc_6467 hqz h_loc_5708 blo_104
  have hi : i < r₁ := by
    have h := (hle x).1
    rw [htx] at h
    exact h
  have hj : j < r₂ := by
    have h := (hle x).2
    rw [htx] at h
    exact h
  obtain ⟨τ, j₁, hj₁, exists_square_parameter_configuration⟩ := hF.2.1 i hi
  obtain ⟨τ', j₂, hj₂, h_loc_3723⟩ := hF'.2.1 j hj
  by_cases hk : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
  · exact h₁ E (AffineRelationSystem.mono (le_max_left _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF
      hF' h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ exists_square_parameter_configuration h_loc_3723 hk
  · exact h₂ E (AffineRelationSystem.mono (le_max_right _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF
      hF' h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ exists_square_parameter_configuration h_loc_3723 hk

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
