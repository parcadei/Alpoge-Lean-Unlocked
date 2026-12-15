module

public import P.MeasureOrLe_M28963
public import P.CoordinateExtensionPrimePower_M88783
public import P.EncodingPrimePowerModuli_M85074

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasureCounting
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceDistributions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distinguished_prime_power_coordinate : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : galois_weight_type L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m s (q i)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → (∀ i, E.RelativeDifferentialPointData m r (q i)) → E.coordinate_extension_condition V →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q (translate_residue_representatives E V))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ h_loc_15316 _ h_le_8100 hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_lt_305 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_18580 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZc
  have h_le_1571 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega)) hZc
  have h_loc_25005 : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos h_lt_305 κ
      nlinarith [E.number_field_measure_eq]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have prime_bound_le : 0 ≤ δ := mul_nonneg E.sc.ramification_index_pos.le (by positivity)
  have exists_square_parameter_configuration : ∀ S : Finset μ, dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q (AdelicMeasure_4.add_residues_on E S V)))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : AdelicMeasure_4.add_residues_on E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [AdelicMeasure_4.add_residues_on]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := AdelicMeasure_4.encoding_prime_power_moduli E V hc1 hnone hsome h_loc_25005 h_loc_15316 h_le_8100 hV S j hj
        (AdelicMeasure_4.coordinate_extension_prime_power E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q (AdelicMeasure_4.add_residues_on E (insert j S) V)))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q (AdelicMeasure_4.add_residues_on E S V))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q V))]
  have hss : AdelicMeasure_4.add_residues_on E Finset.univ V = translate_residue_representatives E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [AdelicMeasure_4.add_residues_on, translate_residue_representatives]
  have hfin := exists_square_parameter_configuration Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have h_le_1868 : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have h_loc_19068 : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast h_le_1868) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.log_terms_le_fractional_powers.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcR))
  have h_le_5802 : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_lt_305.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ pol_110 (by omega)
  have h_mem_91 : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos h_lt_305 _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left h_le_5802 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ h_mem_91.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul h_loc_19068 hδ1 prime_bound_le (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_lt_305.ne'), one_mul]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasureCounting

end
