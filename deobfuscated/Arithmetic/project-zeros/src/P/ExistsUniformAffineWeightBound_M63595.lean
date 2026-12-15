module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.CoordinateExtensionMeasureEstimate_M04437

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_affine_weight_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, h_loc_6413⟩ := BlowupSequenceOpenCover.exists_uniform_affine_relation_bounds (L := L) (κ + 1) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ twisted_real_part_cosine_bound _ hF0 _ dimension_eq h_loc_7286 h_ne_zero_193 hlo_118 hR1 hRb hS hS'
    hU => ?_⟩
  have h_ne_zero_470 : E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_loc_7286.2.2.2.2⟩
  have hS2 : E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) := ArithmeticMeasure_1.relative_point_data_reduce_power E hS hS'
  have hJ1 := ArithmeticMeasure_1.prime_power_coordinate_comparison E twisted_real_part_cosine_bound X Y H H' T hU
  have hJ2 := ArithmeticMeasure_1.residue_lift_comparison E twisted_real_part_cosine_bound X Y H H' T hU
  have h_loc_8809 : ∀ i, E.EncodingSizeBounds m (ArithmeticMeasure_1.prepend_two_weights s₁ s₀ b i)
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact dimension_eq
    · exact h_ne_zero_470
    · exact h_ne_zero_193 z
  have h_loc_23354 : ∀ i, E.EncodingSizeBounds m (ArithmeticMeasure_1.prepend_two_weights s₁ s₀ b i)
      (ArithmeticMeasure_1.finite_type_of_open_fiber_point (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_loc_7286
    · exact h_ne_zero_470
    · exact h_ne_zero_193 z
  rw [ArithmeticMeasure_1.extension_coordinate_pair_relation E m s₁ s₀ b _ _ _ _ _ T h_loc_8809 hJ1, ArithmeticMeasure_1.extension_coordinate_pair_relation E m s₁ s₀ b _ _ _ _ _ T h_loc_23354 hJ2]
  refine h_loc_6413 E hE m r _ _ _ _ _ (ArithmeticMeasure_1.elliptic_relation_descent E hcard) h_loc_8809 h_loc_23354 ?_ ?_ ?_ hJ1 hJ2 ?_
  · rintro (_ | _ | z)
    · exact hR1
    · exact hlo_118
    · exact hRb z
  · rintro (_ | _ | z)
    · exact hS2
    · exact hS'
    · exact hS
  · rintro (_ | _ | z)
    · exact hS'
    · exact hS'
    · exact hS
  · intro i
    have h0 : (fun o => E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives X Y)
        (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
        E.exists_residue_specialization r (ArithmeticMeasure_1.prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o) = fun _ => False := by
      funext o
      simp only [ArithmeticMeasure_1.coordinate_extension_family_bound E twisted_real_part_cosine_bound X Y H H' T i o, ne_eq, not_true_eq_false]
    rw [h0]
    have hτ : 0 < E.sc.τ := E.sc.tau_pos
    simp only [thi_100, Set.ofPred_false, measureReal_empty]
    linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures

end
