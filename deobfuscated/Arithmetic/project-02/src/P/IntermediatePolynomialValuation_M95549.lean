import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem intermediate_polynomial_valuation : uniformizer_existence_condition := by
  intro hC hP hG h_mem_2016 L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (algebraic_relation_of_cofinite_specializations Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.pol_103 l
  have pow_dvd_of_mem_sup_span : ∀ i f, IntegralValuationPresentation b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.ad_mul_vec_eq_zero_map _ _ (hV.valuation_sub_le_one hf (cl i l)), hV.red_sub hf (cl i l), hV.map_algebra_map_eq_algebra_map_residue, sub_eq_zero]
  have exists_factorial_unit_threshold_of_std : ∀ i, IntegralValuationPresentation b (V.v i) (V.z i) := fun i => (pow_dvd_of_mem_sup_span i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, edge_embedding_compatible b (V.v i) := fun i => by
    have := (hC.divisor_degree_1 Ω F _ ((hG L Ω F b hb _ _).2 (exists_factorial_unit_threshold_of_std i)).2.2.1).1
    exact (h_mem_2016 L Ω F b hb _ _ (exists_factorial_unit_threshold_of_std i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.valuation_smul, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.reduction_eq_of_close (hb.pol_103 l) h
  have derivation_residue_set : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.reduce_prime_pow_mul _ _ _ (by rw [hV.ext]; exact hb.dir_103 h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.monodromy_comparison_condition) a (c : Ω), V.v β.1 (c • a) = 1 → V.height_estimate_of_quartic_duplication Ω β a = β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold ResidueValuationFamily.height_estimate_of_quartic_duplication
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.valuation_smul, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, derivation_residue_set _ _ l _ hl h.le, Algebra.smul_def, β.2.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition ((hb.valuation_eq_one_iff_ne_zero hl).1 h1)]
  refine ⟨ex, hV.valuation_smul, scale, hV.red_zero, hV.pow_succ_le_sup, fun i a => hV.reduction_neg, fun i a a' => hV.red_sub,
    fun i a n h => hV.reduction_pow h n, fun i a => hV.red_inv_of_valuation_one, fun i J s a h => (hV.residue_sum_smul_2 s a h).1,
    fun i J s a h => (hV.reduction_prod_of_valuation_le_one s a h).1, const, derivation_residue_set, fun i f p p' hf h => ?_, pow_dvd_of_mem_sup_span, exists_factorial_unit_threshold_of_std, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.residue_sum_smul_2 _ _ fun n _ => by
        rw [hV.valuation_smul]; exact mul_le_one' (hb.dir_103   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [derivation_residue_set _ _ _ _ (h n) (hp n), hV.reduction_pow hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.reduce_prime_pow_mul _ _ _ h.le h'.le,
      hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ ((hV.valuation_eq_one_iff_red_ne_zero h.le).1 h) ((hV.valuation_eq_one_iff_red_ne_zero h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.pow_succ_le_sup, β.2.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
