module
public import P.UniformResiduePairReduction_M26792
public import P.FieldDegreeScaleBound_M80765
public import P.DistScaledTupleExtensionLe_M11148
public import P.CardBadProjectiveTuples_M60577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.NonarchimedeanMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

theorem mean_le_root_mean_square_1 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem galois_prime_window_estimate {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ}
    {ζ : ℝ} (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 (exi_114 (E 0) (E 1)))
    {G : Subgroup residue_coordinate_space} [Fintype G] {ε₁ δ' δ η h_loc_230 ζ' : ℝ}
    (F : GeneralPosition_1.ThetaResidueMeasureData (w.sys P h7) n (E 0) (T.residue_observable_transform P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.prime_index_window_1 Y N') G
      (T.indexed_galois_residue_set β P n (w.galois_degree_bound Y S) k) (w.encode_integral_pair β (H' := w.galois_degree_bound Y S)) (w.galois_integral_label β (H' := w.galois_degree_bound Y S))
      (T.prime_conjugate_data β P (H' := w.galois_degree_bound Y S)) (T.height_estimate_of_quartic_duplication P n) (T.Ari_100 β N') ε₁ δ' δ S η h_loc_230 ζ' (1 / (w.galois_degree_bound Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.galois_degree_bound Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_loc_2879 : ∀ b : Bool × (w.D → Fin (w.galois_degree_bound Y S)),
      NumberField.house ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_1440 : ∀ b : Bool × (w.D → Fin (w.galois_degree_bound Y S)), T.prime_ideal_extension_step (w.encode_integral_pair β b) ≠ 0)
    (h_arg_11755 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.galois_degree_bound Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_arg_474 : (k : ℝ) * (k + 1) / w.galois_degree_bound Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.galois_degree_bound Y S))) × G =>
        ¬ (T.bounded_house_parameters β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x).Num_100 P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.galois_degree_bound Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.galois_degree_bound Y S))) × G,
        if (T.bounded_house_parameters β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x).Num_100 P then
          dist ((T.bounded_house_parameters β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x).modulus_error_estimate P
              (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E))
            (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, com_125.adjusted_scale_bound e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.galois_degree_bound Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.galois_degree_bound Y S with h_le_7456
  set transform_bivariate := T.bounded_house_parameters (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 with hne_103
  set affine_lie_arithmetic_point_transfer : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    projective_tuple_condition (GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G) (GeneralPosition_1.padic_residue_locus (P : ℕ) (T.indexed_galois_residue_set β P n H' k)) x
    with h_le_4780
  have h_loc_14087 : ∀ x, affine_lie_arithmetic_point_transfer x → (transform_bivariate x).Num_100 P := fun x hx =>
    (T.galois_house_bound β hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 hIn hP hn F.lifts.off x).2
      (by rw [T.encoded_pair_residue_locus β hk hx]; exact hx)
  have h_loc_13512 := GeneralPosition_1.card_bad_projective_tuples (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.parameter_nonempty
  have h_le_6895 : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have tan_101 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have tangent_size_one_of_height_axioms : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right tan_101 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_arg_474
  have h_loc_240 : ((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine h_loc_13512.trans (le_of_eq ?_)
    rw [mul_one_div]
  have h_le_4357 : ((Finset.univ.filter fun x => ¬ (transform_bivariate x).Num_100 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_loc_14087 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (transform_bivariate x).Num_100 P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right h_le_4357 h_le_6895.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_loc_240
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.measure_eq_of_bound
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.ramification_index_pos; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : nonnegative_function_family_bound n om := com_125.Cone.PrimeMeasures.nonnegative_family_bound_mono F.hyps.concatenate_intervals hi₀
    have hst := com_125.PrimeMeasureWeights.induction_family_bounds F.hyps
    set h_loc_7002 := sum_filtration_increments (w.sys P h7) n (com_125.PrimeIntegrals_1.rescaled_error_bound t ((k : ℝ) * t) e om) (E 0) ⊞₂
      sum_filtration_increments (w.sys P h7) n (com_125.PrimeIntegrals_1.perturbed_bound e om) (T.residue_observable_transform P n (E 1)) with h_arg_1166
    have h_loc_7381 : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, com_125.adjusted_scale_bound e om] E =
        (w.core P).exi_102 h_loc_7002 := by
      rw [T.uniform_residue_pair_reduction h7 hIn hP hn hst.1 hst.2 hE, h_arg_1166, (w.core P).map_pair_add]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (tuple_scalar_extension (P : ℕ) (GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G)
          (GeneralPosition_1.theta_level_weight (w.sys P h7) n om (E 0) (T.residue_observable_transform P n (E 1)) t e (w.prime_index_window_1 Y N') G (T.Ari_100 β N' ∘ w.encode_integral_pair β))
            y).exi_113 ((0 : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ)))) h_loc_7002 with hd
    have exists_square_parameter_configuration : ∀ x, (transform_bivariate x).Num_100 P → dist ((transform_bivariate x).modulus_error_estimate P (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E))
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, com_125.adjusted_scale_bound e om] E) =
          d (T.galois_reindex_tuple β hk x) := by
      intro x hx
      rw [hne_103, T.prime_power_coordinate_bound_1 β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x hx, h_loc_7381,
        (w.core P).coordinate_map_isometry.dist_eq]
    have h_loc_8823 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => GeneralPosition_1.theta_level_point_estimate F y
    have has_matrix_derivative_at_ratio : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have h_loc_6700 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have h_loc_5629 : ∀ x, (if (transform_bivariate x).Num_100 P then dist ((transform_bivariate x).modulus_error_estimate P (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E))
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, com_125.adjusted_scale_bound e om] E) else 0) ≤
        (if affine_lie_arithmetic_point_transfer x then d x else 0) + (if affine_lie_arithmetic_point_transfer x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (transform_bivariate x).Num_100 P <;> by_cases hx : affine_lie_arithmetic_point_transfer x
      · rw [if_pos hg, if_pos hx, if_pos hx, exists_square_parameter_configuration x hg, T.encoded_pair_residue_locus β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, exists_square_parameter_configuration x hg, zero_add]; exact h_loc_8823 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact has_matrix_derivative_at_ratio x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact h_loc_6700
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => h_loc_5629 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if affine_lie_arithmetic_point_transfer x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have h_loc_9143 := GeneralPosition_1.residue_locus_scaled_distance F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h_loc_9143
    have hj := mean_le_root_mean_square_1 (fun x => if affine_lie_arithmetic_point_transfer x then d x else 0)
      (fun x => by by_cases hx : affine_lie_arithmetic_point_transfer x <;> simp only [hx, if_true, if_false] <;> [exact has_matrix_derivative_at_ratio x; exact le_rfl])
    have hsq : ∀ x, (if affine_lie_arithmetic_point_transfer x then d x else 0) ^ 2 = if affine_lie_arithmetic_point_transfer x then d x ^ 2 else 0 := fun x => by
      by_cases hx : affine_lie_arithmetic_point_transfer x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if affine_lie_arithmetic_point_transfer x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_arg_11755)
      rw [← e1]
      exact h_loc_9143
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_loc_240 h_loc_6700
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_arg_474
    calc _ ≤ ((∑ x, if affine_lie_arithmetic_point_transfer x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum h_le_6895.le
      _ = (∑ x, if affine_lie_arithmetic_point_transfer x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end com_125.Field.Quantitative_1.NonarchimedeanMeasure
