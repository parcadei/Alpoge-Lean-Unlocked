module

public import P.ConfigurationMapNormalization_M98452
public import P.UniformFamilyIntegralBound_M08896

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.DeterminantSemiInvariant
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)
theorem different_bound_le_scale {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) : isi_100 (R.pow_100 a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, extension_size_le⟩, -, h_mem_1067⟩ := id ha
  obtain ⟨-, -, h_loc_22551⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  obtain ⟨P, h_loc_14536, hP⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists (RationalUltrascale.depth sc m).ω h_loc_22551 (by norm_num)
  have h_loc_2995 : P ∈ sc.ω.S := h_loc_14536
  rw [hn] at hP
  obtain ⟨E, hE⟩ := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P h_loc_2995
  have hτ := sc.tau_pos
  have hle_121 : w.prime_power_approximation_1 P m (RationalUltrascale.depth sc m).τ E (fun _ => w.conjugate_integer_family 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun p => a p.2) E) ≤ sc.e := hP E hle_121
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_2995
  have h_loc_6445 := w.exists_derivation_over_algebraic_extension.uniform_family_integral_bound P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (h_mem_1067 p.2).1) (fun p μ _ => (h_mem_1067 p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have h_loc_10644 : isi_100 (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) = isi_100 (R.pow_100 a q X) := (w.projection_preserves_coordinate_and_size (hIn h_loc_2995) _).2
  have h_loc_16003 : isi_100 (R.pow_100 a q X) ≤ sc.e + isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun p => a p.2) E) := by
    rw [← h_loc_10644]
    calc isi_100 (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) = dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) 0 := rfl
      _ ≤ dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun p => a p.2) E) +
          dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.card_eq_finrank_1, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hT := sc.hundred_le_thirtieth_power
  have h_loc_2831 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 25 with h | h
    · linarith
    · have h2 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_le_1176 : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_2995).2
  have h_le_110 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_loc_631 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_loc_19448
  have h_le_3717 : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' h_loc_631 h_le_110 (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_bound_eq
  have combine_arithmetic_bounds : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) h_le_3717 (mul_nonneg (Nat.cast_nonneg _) h_le_110) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact combine_arithmetic_bounds
  have hC : isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := h_loc_6445
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.linear_count_le_log_cube]
  linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.DeterminantSemiInvariant
