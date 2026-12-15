import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem matrix_valuation_estimate_3 : intermediate_valuation_density := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.has_100
  obtain ⟨X⟩ := k.linear_independent_of_local_matrix (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := exists_related_labelled_polynomials hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.finite_discriminant_bound L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, map_ring_bifiltration_exp_mul_exp, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, level_subgroup_of_matrix_and_polynomial, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using map_ring_bifiltration_exp_mul_exp c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (level_subgroup_of_matrix_and_polynomial i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.valuation_algebra_map_le_one _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.field_algebra_condition_18 Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := curve_point_vanishing_of_fiber_hypotheses _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
    have a3 : x.finrank_le_sum_local_contributions 0 (s i / x.exists_bounded_homogeneous_reduction ^ low s x) := by
      have := x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((f1 x).2.1 i) (b := x.exists_bounded_homogeneous_reduction ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hp, x.rec_101 hC.algebraic_extension_condition_3, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have le_one_sub_inv_mul := x.place_condition_pow hC a3 n
    rw [← c2, show φ / x.exists_bounded_homogeneous_reduction ^ (n * low s x) = c • (a * (s i / x.exists_bounded_homogeneous_reduction ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.exists_integral_fraction_of_valuation_le_one hC c (by simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 a1 le_one_sub_inv_mul),
      x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 a1 le_one_sub_inv_mul, x.valuation_bound_of_curve_expansion hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.exists_bounded_homogeneous_reduction ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, level_subgroup_of_matrix_and_polynomial, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have matrix_criterion_of_valuation_reduction := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / coordinate_value_sup M (local_section_value M s) i = r := fun i => by
      rw [hr i, ← (level_subgroup_of_matrix_and_polynomial i).2, mul_div_cancel_right₀ _ (matrix_criterion_of_valuation_reduction i)]
    have := S.pos
    have hm : σ * φ ∈ galois_double_theta_translate Ω ((n + 1) • exists_linear_derivation_matrix Ω s) := (hC.algebraic_extension_condition_1 Ω F _ _).2 fun x => by
      have := x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((hC.algebraic_extension_condition_1 Ω F _ _).1 hσ.2.1 x) ((hC.algebraic_extension_condition_1 Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [valuation_norm, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end w_arith.ValuedFieldExtensions_5.Inter
