module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.OneLeLowerScale_M82776
public import P.MeasureOrLe_M28963
public import P.ReprLiftApply_M90078
public import P.DistinguishedPrimePowerCoordinate_M44164

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure

theorem augmented_matrix_weight_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : galois_weight_type L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i))
      (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), G = augmented_integer_matrix_1 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m s (q i)) → (∀ i, E.EncodingSizeBounds m s (q' i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → E.coordinate_extension_condition X → E.coordinate_extension_condition W →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ArithmeticMeasureCounting.distinguished_prime_power_coordinate (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := AdelicMeasure_10.relative_differential_point_data_powers (L := L)
  obtain ⟨c₄, h₄⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  obtain ⟨h_loc_8047, h₅⟩ := NumberFieldDensity_1.relative_differential_family_bound_1 (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ h_loc_8047)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    h_mem_1994 h_mem_1440 h_le_2865 h_ne_zero_245 h_loc_15354 h_le_3896 hres => ?_⟩
  subst hG
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_le_6116 : ∀ k₀ ≤ max k₁ k₂, E.galois_weight_bound_1 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    galois_weight_bound_1.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ map_zeta_ratio hk)) h_mem_1440
  obtain ⟨hm1, hmn, h_loc_17113, hon, -⟩ := hfX none
  obtain ⟨e, lie_weight_generator, h_arg_8943, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 h_loc_17113 hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let padic_valuation_scale : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have module_condition_of_extension : ∀ i, NeZero (padic_valuation_scale i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have h_le_8100 : ∀ i, E.RelativeDifferentialPointData m r (padic_valuation_scale i) := fun i => by
    cases i with
    | none => exact lie_weight_generator
    | some _ => exact h_arg_8943
  have h_loc_15316 : ∀ i, E.EncodingSizeBounds m s (padic_valuation_scale i) := fun i =>
    ⟨hm1, hmn, h_loc_17113, hon, h₄ E (hE.mono (by omega)) m r (padic_valuation_scale i) hm1 h_loc_17113 hmn hr (h_le_8100 i)⟩
  have twisted_real_part_cosine_bound : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := lie_weight_generator.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound)).1 h2
  have h_le_7967 : ∀ k : μ, E.P ^ r ∣ padic_valuation_scale (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
  obtain ⟨V, h_lt_1051, hV⟩ := h₅ E (hE.mono (by omega)) m r q padic_valuation_scale X h_le_2865 h_le_8100 h_loc_15354
  have hτ := E.sc.tau_pos
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q padic_valuation_scale X V hcard (fun i => hfX i) h_loc_15316
    (fun _ => h_le_6116 k₁ (le_max_left _ _)) h_le_2865 h_le_8100 h_loc_15354 h_lt_1051 (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s padic_valuation_scale V rfl (fun _ => rfl) hcard hr h_loc_15316
    (h_le_6116 k₂ (le_max_right _ _)) h_le_8100 h_lt_1051
  have h_loc_7596 : ∀ i, thi_100 (fun o => E.exists_residue_specialization r (PlaceDistributions.translate_residue_representatives E V i) o ≠ E.exists_residue_specialization r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ thi_100 (fun o => E.exists_residue_specialization r (X none) o ≠ E.exists_residue_specialization r (V none) o ∨
            E.exists_residue_specialization r (W none) o ≠ E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X none o) := by
            apply PlaceDistributions.locus_measure_mono
            intro o ho
            rw [PlaceDistributions.augmented_coordinates_none]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (PlaceDistributions.measure_or_le _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ thi_100 (fun o => (E.exists_residue_specialization r (X (some k)) o ≠ E.exists_residue_specialization r (V (some k)) o ∨
            E.exists_residue_specialization r (X none) o ≠ E.exists_residue_specialization r (V none) o) ∨
            E.exists_residue_specialization r (W (some k)) o ≠ E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X (some k) o) := by
            apply PlaceDistributions.locus_measure_mono
            intro o ho
            rw [PlaceDistributions.augmented_coordinates_some]
            by_contra hc
            push Not at hc
            apply ho
            rw [PlaceDistributions.specialization_augmented_some E V r k (h_le_7967 k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ thi_100 (fun o => E.exists_residue_specialization r (X (some k)) o ≠ E.exists_residue_specialization r (V (some k)) o ∨
            E.exists_residue_specialization r (X none) o ≠ E.exists_residue_specialization r (V none) o) +
            thi_100 (fun o => E.exists_residue_specialization r (W (some k)) o ≠ E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X (some k) o) :=
          PlaceDistributions.measure_or_le _ _
        _ ≤ (thi_100 (fun o => E.exists_residue_specialization r (X (some k)) o ≠ E.exists_residue_specialization r (V (some k)) o) +
            thi_100 (fun o => E.exists_residue_specialization r (X none) o ≠ E.exists_residue_specialization r (V none) o)) +
            thi_100 (fun o => E.exists_residue_specialization r (W (some k)) o ≠ E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X (some k) o) := by
          gcongr
          exact PlaceDistributions.measure_or_le _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) padic_valuation_scale q' (PlaceDistributions.translate_residue_representatives E V) W hcard h_loc_15316
    (fun i => h_mem_1994 i) (fun _ => h_le_6116 k₁ (le_max_left _ _)) h_le_8100 h_ne_zero_245 (PlaceDistributions.coordinate_extension_augmented E h_lt_1051) h_le_3896 h_loc_7596
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.number_field_measure_eq]
  have h_le_3225 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have h_lt_1098 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz h_le_3225
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q' W))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) padic_valuation_scale (PlaceDistributions.translate_residue_representatives E V))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X))
  have t2 := dist_triangle (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) padic_valuation_scale (PlaceDistributions.translate_residue_representatives E V)))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) padic_valuation_scale V)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end NumberFieldMeasure

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
