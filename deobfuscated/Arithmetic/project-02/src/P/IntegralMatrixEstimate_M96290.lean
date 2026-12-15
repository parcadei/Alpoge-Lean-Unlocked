import P.FiniteExceptionalPlacesDivFramePow_M69668

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

namespace IntegerSupport

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem symbol (hL : Bou_101) (hC : local_expansion_and_residue_laws) (hA : matrix_integrality_condition_2) (hO : integral_matrix_condition_1) (X : Frame k F) (n : ℤ)
    (z : Place_1 k F → F) (hz : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) (Y : DerivationEmbeddingInvariance k F (Place_1 k F))
    (hc : ∀ P i q, Y.c P i q = eval_two_relation_of_algebraic_coefficients X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = exists_simple_lie_retract X n (exists_finite_valuation_test X f) q) ∧
      Y.TensorDensityOperator n T fun P i => P.exists_nonzero_coeff_expansion (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, h_loc_9241⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (exists_finite_valuation_test X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.finrank_le_sum_local_contributions (i - n * X.K P) g := fun P i g => by
    simp only [DerivationEmbeddingInvariance.G, hc]
    exact coeff_vanish_iff_local_order hC X n (hz P) i g
  have hα : ∀ P i, P.exists_nonzero_coeff_expansion (z P) i (f * X.D (z P)) = eval_two_relation_of_algebraic_coefficients X (-1) (z P) P i f := fun P i => by
    simp only [eval_two_relation_of_algebraic_coefficients, zpow_neg_one, div_inv_eq_mul]
  have hB := finite_exceptional_places_div_frame_pow hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← h_loc_9241] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.valuation_pow_degree_le_of_total_degree_le (exists_finite_valuation_test X f (z P)))).toNat with h_loc_22791
  have hN : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (1 - N) (exists_finite_valuation_test X f (z P)) := fun P => by
    by_cases h : P.finrank_le_sum_local_contributions 0 (exists_finite_valuation_test X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.valuation_pow_degree_le_of_total_degree_le (exists_finite_valuation_test X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.valuation_pow_degree_le_of_total_degree_le (exists_finite_valuation_test X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.valuation_pow_degree_le_of_total_degree_le (exists_finite_valuation_test X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.valuation_pow_degree_le_of_total_degree_le (exists_finite_valuation_test X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := exists_simple_lie_retract X n (exists_finite_valuation_test X f)
      map_add' := fun a b => by simp only [exists_simple_lie_retract, map_add]; ring
      map_smul' := fun c a => by
        simp only [exists_simple_lie_retract, h_loc_9241, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P h_loc_22298 g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have has_independent_restrictions : P.finrank_le_sum_local_contributions 0 (exists_finite_valuation_test X f (z P)) := by simpa using h_loc_22298
    rw [hG, zero_sub] at hg ⊢
    exact (h3 has_independent_restrictions g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [DerivationEmbeddingInvariance.m, hc, ht]
    show eval_two_relation_of_algebraic_coefficients X n (z P) P j (exists_simple_lie_retract X n (exists_finite_valuation_test X f) _) = _
    rw [h5, h_loc_9241]
  · simpa only [hα] using finite_special_dimension_locus hL hC X z hz (-1) f

end IntegerSupport

theorem integral_matrix_estimate_3 : integral_matrix_invertibility_condition := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : DerivationEmbeddingInvariance k F (Place_1 k F) :=
    { c := fun P i => IntegerSupport.laurent_coefficient_linear_map hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => IntegerSupport.finite_special_dimension_locus hL hC X z hz n q
      dual := fun P i j => IntegerSupport.coefficient_uniformizer_monomial hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.finrank_le_sum_local_contributions (i - n * X.K P) q := fun P i q =>
    IntegerSupport.coeff_vanish_iff_local_order hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    IntegerSupport.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := IntegerSupport.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [DerivationEmbeddingInvariance.coordinate_apply_eq_c]; exact hq y hy⟩

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
