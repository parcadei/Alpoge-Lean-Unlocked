module

public import P.NonzeroPolynomialEntryBound_M75265
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisPowerSeriesBound_M56326
public import P.EncodingBoundsOfSmallRange_M23469

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_action_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → PolynomialListBounds L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.PolynomialListSizeBounds f n m F Λ → f a τ i ≠ 0 →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * F) q → siegel_uniformization_1 X →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F
               (E.galois_index_step (τ, i)))) q X))
        (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (E.frame_vanishing_and_independence (prime_sum_parameters E (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F (E.galois_index_step (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_matrix_estimate hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 hX => ?_⟩
  obtain ⟨-, h_le_6571, hne_107, -, -, h_le_3436, h_loc_46, h_mem_1413, hdR, hap, h_le_3987, h_le_520, h_le_6849⟩ := nonzero_polynomial_entry_bound E hI period_pairing_add_left_1 h_loc_5708
  have hS : E.RelativeDifferentialPointData m F q := E.relative_differential_of_arithmetic h_loc_23479
  have hm1 : 1 ≤ m := hI.one_le_parameter.trans hI.n_le_m
  have blo_104 : E.coordinate_extension_condition (fun _ : Option Empty => X) := by
    unfold BlowupSequenceOpenCover.coordinate_extension_condition
    exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, thi_100 (fun ω => E.exists_residue_specialization F ((fun _ : Option Empty => X) j) ω ≠
      E.matrix_prime_power_coordinates 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.matrix_prime_power_coordinates 1 F (fun _ : Option Empty => X) j ω = E.exists_residue_specialization F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [BlowupSequenceOpenCover.matrix_prime_power_coordinates]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : thi_100 (fun _ : characteristic_locus => False) = 0 := by simp [thi_100]
    rw [h0]
    have := E.sc.tau_pos
    positivity
  have h := h₁ E hE (μ := Empty) m F (galois_polynomial_bounds (E.galois_index_step (τ, i)).1 (E.galois_index_step (τ, i)).2 F)
    (witt_polynomial_bounds E F (E.galois_index_step (τ, i)))
    (fun _ => E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F (E.galois_index_step (τ, i))))
    (fun _ => E.frame_vanishing_and_independence (prime_sum_parameters E (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F (E.galois_index_step (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.m_le_z hI.nat_abs_le_level_bound h_mem_1413 hdR hap h_le_3987 h_le_520 h_le_6849
    (fun _ => h_le_6571) (fun _ => hne_107) (fun _ => h_le_3436) (fun _ => h_loc_46) (fun _ => hS) (fun _ => hS) blo_104 blo_104 hpr
  simpa [BlowupSequenceOpenCover.residue_family_element, Finset.univ_unique, finset_sum_character_singleton] using h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8

end
