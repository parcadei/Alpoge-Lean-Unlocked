module

public import P.PadicPointProximityMono_M79457
public import P.ModularScaleInduction_M74885
public import P.NonnegativeFamilyBoundSmul_M33010
public import P.NonnegativeFamilyBoundSum_M69900

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures.DiscreteFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem refined_approximation_weight_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem coordinate_weight_le_one {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    coordinate_weight_family f h η β j μ ≤ 1 := by
  rcases coordinate_weight_binary f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem local_weight_apply {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    local_weight_1 (n := k) f h η t j μ ≤ k := by
  unfold local_weight_1
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => refined_approximation_weight_le_one _ _ _ _ _
    _ = k := by simp

theorem add_le_product_card {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem rank_add_card_le {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := add_le_product_card (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem adjoint_weight_le_radius {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem coordinate_weight_support (hW : com_125.pri_102) {ω : indexed_polynomial_family_parameter_condition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : NumberFieldApproximationData ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (eva_108 : coordinate_weight_family f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := coordinate_weight_support_2 hW hw hP β j μ eva_108
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem galois_coordinate_card_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_arg_5299 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_mem_156 : NumberFieldApproximationData ω n k f β₀ h η) (h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    prime_family_estimate ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => h_le_6114 P hP⟩
  · exact nonnegative_family_bound_smul_4 (sign_order_family_bound (coordinate_weight_family_bound h_mem_156 α.1) (local_weight_nonnegative_1 h_mem_156 α.1.1) α.2.1) c₀
  · have wed_100 : (c₀ • local_section_transform_1 (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_arg_5299).trans ?_
      simp only [local_section_transform_1, sign_order_of_bounds]
      have hb := coordinate_weight_le_one f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (local_weight_apply f h η α.1.1 m μ)
    calc ((c₀ • local_section_transform_1 (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast wed_100
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := rank_add_card_le hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem prime_measure_coordinate_estimate (hW : com_125.pri_102) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_arg_5299 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_mem_156 : NumberFieldApproximationData ω n k f β₀ h η) (h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    prime_family_estimate ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • indexed_sign_order (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := h_mem_156.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => h_le_6114 P hP⟩
  · exact nonnegative_family_bound_smul_4 (sign_order_profile_nonnegative_bound hh (coordinate_weight_family_bound h_mem_156 α.1.1) (local_weight_nonnegative_1 h_mem_156 α.1.1.1)
      (fun j μ eva_108 => coordinate_weight_support hW h_mem_156 hP α.1.1 j μ eva_108) α.1.2) c₀
  · have wed_100 : (c₀ • indexed_sign_order (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_arg_5299).trans ?_
      simp only [indexed_sign_order, sign_order_of_profiles]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (local_weight_apply f h η α.1.1.1 m μ) ?_
      rcases coordinate_weight_binary f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, h_le_8774⟩ := coordinate_weight_support_2 hW h_mem_156 hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact adjoint_weight_le_radius hh hμ1 h_le_8774 α.1.2
    calc ((c₀ • indexed_sign_order (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast wed_100
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := rank_add_card_le hcard α.1.1

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures.DiscreteFieldMeasure
