module

public import P.CombineCoordinateFamilies_M58192
public import P.CardDomainDivScaleLe_M31379

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

theorem exists_witt_relation_constant : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L) (s : galois_weight_type L) (coordinate_field_condition_var h_loc_24982 : ι → ℕ) [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_24982 i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (coordinate_field_condition_var i)) → (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, h_loc_24982 i * E.Υ ≤ coordinate_field_condition_var i) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var (fun i => combine_coordinate_families (X i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s coordinate_field_condition_var h_loc_24982 _ _ X D hι haf finite_place_sum_of_projective_image hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_le_8627 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZT
  have h_loc_10830 : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos h_diff κ, E.number_field_measure_eq]
    linarith
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have inertia_action_of_finite_order : ∀ {b : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds m b q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have h_loc_7596 : ∀ i, thi_100 (fun o => E.w.conjugate_integer_family 1 (combine_coordinate_families (X i) (D i)) o ≠
      E.w.conjugate_integer_family 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.conjugate_integer_family 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_of_place_bounds (X i) (D i) (siegel_uniformization_coordinate_extension hXD i)
      (fun y => -exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) y) (recursive_degree_bound_1 := h_loc_24982 i) (fun δ => neg_residual_bound E δ)).2
    rw [neg_residual_comp_uniformization]
    refine le_trans (le_of_eq (FiniteMeasureModels.frame_matrix_congr fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < coordinate_field_condition_var i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (coordinate_field_condition_var i))
      have h_loc_7122 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have h_mem_1918 : ((h_loc_24982 i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ coordinate_field_condition_var i := by exact_mod_cast hq i
      have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have height_ratio_le : (Fintype.card E.w.D :  ℝ) * ((h_loc_24982 i : ℕ) : ℝ) / coordinate_field_condition_var i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX h_loc_7122]
        nlinarith [mul_le_mul_of_nonneg_left h_mem_1918 has_matrix_derivative_at_ratio]
      exact le_trans height_ratio_le (card_domain_div_scale_le       E hc1 h_le_8627)
  have h_loc_20222 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_weight_modulus_comparison E.ℛ (q := coordinate_field_condition_var) (q' := h_loc_24982) (q'' := coordinate_field_condition_var) (a := a) (a' := fun _ => s)
    h_loc_10830 hc1 (fun i => inertia_action_of_finite_order (haf i)) (fun i => inertia_action_of_finite_order (finite_place_sum_of_projective_image i)) hle (fun i => (haf i).2.2.2.2) (fun i => (finite_place_sum_of_projective_image i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => combine_coordinate_families (X i) (D i)) hXD (siegel_uniformization_coordinate_restriction hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) h_loc_7596
  have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have h_loc_18580 : 0 < E.sc.T := by linarith
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos h_diff k) (pow_le_pow_left₀ h_diff.le h_le_8627 k)
  calc _ ≤ _ := E.S.res.dist_residue_map_le_1 _ _
    _ ≤ _ := h_loc_20222
    _ ≤ _ := h_loc_6344

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
