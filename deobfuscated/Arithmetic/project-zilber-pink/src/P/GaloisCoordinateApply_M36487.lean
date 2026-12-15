module
public import P.GaloisCoordinateApply_M07334
public import P.TraceBoundObservableOfProjection_M48425
public import P.ThetaResidueMeasureData_M54921
public import P.EventualResidueModelMove_M10682

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.PrimePlaceMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)


theorem galois_coordinate_apply (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [FlatUltrafilterModel.galois_indexed_integer, Module.Basis.repr_sum_self]

theorem house_indexed_integer_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.extension_set_of_finset) :
    NumberField.house ((w.galois_indexed_integer β j : 𝓞 L) : L) ≤ w.extension_set_of_finset * (Fintype.card w.D * H') := by
  refine (w.radial_contraction.house β (w.galois_indexed_integer β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [galois_coordinate_apply]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem house_scaled_galois_integer_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.extension_set_of_finset)
    (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset) :
    NumberField.house ((T.m₀ : L) * (w.galois_indexed_integer β j : L)) ≤ w.extension_set_of_finset ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := house_indexed_integer_le (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.galois_indexed_integer β j : 𝓞 L) : L)
        ≤ w.extension_set_of_finset * (w.extension_set_of_finset * (Fintype.card w.D * H')) := mul_le_mul T.initial_size_le_extension_bound hu (NumberField.house_nonneg _) hc
    _ ≤ w.extension_set_of_finset * (w.extension_set_of_finset * (w.extension_set_of_finset * H')) := by gcongr
    _ = w.extension_set_of_finset ^ 3 * H' := by ring

theorem house_denominator_le : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.extension_set_of_finset * w.card_root_scale Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem coe_shifted_galois_integer (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.galois_indexed_integer β b.2 : L) := by
  obtain ⟨evr_100, blm_100⟩ := b
  cases evr_100 <;> simp [FlatUltrafilterModel.PrimeIndexedIdealData.prime_ideal_extension_step, FlatUltrafilterModel.encode_integral_pair]

theorem denominator_bound_of_height_le (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.extension_set_of_finset) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ≤ w.card_root_scale Y)
    (h2 : 2 * w.extension_set_of_finset * w.card_root_scale Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.galois_degree_bound Y S))) :
    NumberField.house ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.extension_set_of_finset := by linarith
  have hr : 0 ≤ w.card_root_scale Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h_loc_16502 : 0 ≤ w.extension_set_of_finset * w.card_root_scale Y := mul_nonneg hc hr
  have hm := house_scaled_galois_integer_le T β b.2 hc hd
  have h_loc_24669 : w.extension_set_of_finset * (3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S) ≤ w.extension_set_of_finset * w.card_root_scale Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.extension_set_of_finset ^ 3 * (w.galois_degree_bound Y S : ℝ) ≤ w.extension_set_of_finset * w.card_root_scale Y / 3 := by nlinarith
  rw [coe_shifted_galois_integer]
  obtain ⟨evr_100, blm_100⟩ := b
  cases evr_100
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := house_denominator_le T
    have log_height_add_le_of_finrank_le := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.galois_indexed_integer β blm_100 : L))
    linarith

theorem galois_coordinate_height_bound_1 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.extension_set_of_finset) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset)
    (hS : 100 ≤ S) (hc : w.extension_set_of_finset ^ 10 ≤ S) (h3 : 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ≤ w.card_root_scale Y)
    (b : Bool × (w.D → Fin (w.galois_degree_bound Y S))) :
    T.prime_ideal_extension_step (w.encode_integral_pair β b) ≠ 0 := by
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  obtain ⟨evr_100, blm_100⟩ := b
  obtain ⟨c0⟩ := (w.is_transcendence_basis_sum_elim β).index_nonempty
  have hn : 1 ≤ w.galois_degree_bound Y S := by
    have := (blm_100 c0).isLt
    omega
  have hu0 : w.galois_indexed_integer β blm_100 ≠ 0 := by
    intro h
    have h' := galois_coordinate_apply β blm_100 c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.initial_size_pos.ne'
  cases evr_100
  · simpa [FlatUltrafilterModel.PrimeIndexedIdealData.prime_ideal_extension_step, FlatUltrafilterModel.encode_integral_pair] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [coe_shifted_galois_integer] at hz
    have h_loc_8439 : (T.H : L) + (T.m₀ : L) * (w.galois_indexed_integer β blm_100 : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have h_loc_10250 : (T.H : L) = -((T.m₀ : L) * (w.galois_indexed_integer β blm_100 : L)) := by linear_combination h_loc_8439
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.extension_set_of_finset ^ 3 * w.galois_degree_bound Y S := by
      rw [h_loc_10250, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (house_scaled_galois_integer_le T β blm_100 hc0 hd)
    have hr : 0 ≤ w.card_root_scale Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.galois_degree_bound Y S : ℝ) ≤ w.card_root_scale Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.galois_degree_bound Y S := by exact_mod_cast hn
    have h_loc_24420 : 0 < w.card_root_scale Y := by nlinarith
    have h_lt_1189 : 0 < S := by linarith
    have exc_101 : 0 ≤ S⁻¹ := inv_nonneg.2 h_lt_1189.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one exc_101 ht (by norm_num)
    have hlo_110 : w.extension_set_of_finset ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.extension_set_of_finset ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.extension_set_of_finset ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.extension_set_of_finset * ‖φ (T.H : L)‖ ≤ w.extension_set_of_finset * (w.extension_set_of_finset ^ 3 * w.galois_degree_bound Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.extension_set_of_finset ^ 4 * (w.galois_degree_bound Y S : ℝ) ≤ w.extension_set_of_finset ^ 4 * (w.card_root_scale Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have spe_100 : w.extension_set_of_finset ^ 4 * S⁻¹ ^ 200 * w.card_root_scale Y < 1 * w.card_root_scale Y := mul_lt_mul_of_pos_right hq h_loc_24420
    have finite_prime_condition_of_max_valuation_diff : w.extension_set_of_finset * (w.extension_set_of_finset ^ 3 * w.galois_degree_bound Y S) = w.extension_set_of_finset ^ 4 * (w.galois_degree_bound Y S : ℝ) := by ring
    have integral_polynomial_hypothesis_of_aux_conditions : w.extension_set_of_finset ^ 4 * (w.card_root_scale Y * S⁻¹ ^ 200) = w.extension_set_of_finset ^ 4 * S⁻¹ ^ 200 * w.card_root_scale Y := by ring
    linarith

end com_125.Field.Quantitative_1.PrimePlaceMeasure_2
