import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.PrimeLocalAnalysis
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)

namespace prime_exponent_bound

private theorem estimate_double_weights_zero {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S (sum_weights a a) 0 = √2 * g_of_lefschetz_and_symmetric_operators S a 0 := by
  unfold g_of_lefschetz_and_symmetric_operators map_111
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_weights, sum_100]
  ring

end prime_exponent_bound

theorem core_bound_holds_1 : prime_exponent_bound_of_height_transfer := by
  intro arithmetic_bound_condition_2 transfer scale_condition_6 scale_condition_2 nnreal_estimate A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c int_109 hy hc
  obtain ⟨h_loc_7261, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_loc_531, h_arg_5258, -, -, -, h_arg_8435, -⟩ := w_arith.E.residue_measure_theorem
  choose I hI using int_109.1
  obtain ⟨V, I', hdisj, hV⟩ := h_loc_531 (Finset.univ.biUnion I) z
  have h_loc_16461 : CharZeroCoordinateData (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_arg_5258 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      int_109 (fun _ => le_rfl) (by simp [thi_100])
    simpa using h
  have h_subset_77 : ∀ β, Loc (V β) := fun β => h_loc_16461.1 (.inr β)
  obtain ⟨g, hoff⟩ := h_arg_8435 Z V 0 int_109.1 h_subset_77 (by rw [hV.2]; exact int_109.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_le_2297 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)
    omega
  have exists_bihomogeneous_coordinates := nnreal_estimate K hK
  have h_loc_5326 : K.sequence_level_condition c (g • y) := (exists_bihomogeneous_coordinates.mv g y h_loc_7261.1).2.2.1 c h_loc_7261
  have ht := transfer K.S y (g • y) (exists_bihomogeneous_coordinates.low c y h_loc_7261 hQ) (exists_bihomogeneous_coordinates.low c (g • y) h_loc_5326 hQ)
  refine ⟨g, V, h_loc_16461, ⟨?_, ?_⟩, prime_exponent_bound.estimate_double_weights_zero K.S a⟩
  · have h := exists_bihomogeneous_coordinates.box c c y (g • y) h_loc_7261 h_loc_5326 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (arithmetic_bound_condition_2 K.S).mono ((arithmetic_bound_condition_2 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.prime_density_constant_le, hK.first_scale_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.weighted_realization_estimate P V w a (g • y) e (i * K.π) := by
        simpa using (scale_condition_6 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 int_109.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := scale_condition_2 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.trdeg_of_independent_coordinate_polynomials hP int_109.1 h_subset_77 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.valuation_bound_le_one])⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
