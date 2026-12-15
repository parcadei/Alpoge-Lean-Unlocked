module
public import P.LocalBallParameterBounds_M82276
public import P.UniformEncodingSizeBounds_M52649
public import P.FiniteBallScaleParameters_M17391
public import P.DyadicIntegralSumBound_M75330
public import P.IndexedWeightNonneg_M08063
public import P.UltrafilterScaleOfBounds_M44372
public import P.PrimeFamilyScaleBound_M39921
public import P.BaseChangeCompatibilityMono_M08946
public import P.WittFiltrationFinsetProd_M08306
public import P.PolynomialScaleBoundOfMeasure_M42149
public import P.ExistsFiniteIndexFamilies_M45982
public import P.ProfileBoundOfMeasurableBounded_M13029

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace ArithmeticAverages
open com_125.ValuativeRankOneBounds

section local_section_analytic_derivative_condition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA is_term_binary_apply : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem local_ball_parameter_bounds (h_le_8075 : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  com_125.ArithmeticAverages.local_ball_parameter_bounds h_le_8075.1

theorem product_le_global_bound (h_le_8075 : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  com_125.ArithmeticAverages.product_le_global_bound h_le_8075.1

theorem local_ball_family_estimate (h_le_8075 : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, nonnegative_function_family_bound (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    prime_family_estimate ω S (2 * m) a :=
  com_125.ArithmeticAverages.local_ball_family_estimate h_le_8075.1 hc hst hle

theorem local_ball_estimate_of_fin_family (h_le_8075 : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g Lp m (2 ^ h) k wd r iA is_term_binary_apply) (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : polynomial_scale_bound κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (conjugate_projector_intertwining (2 ^ h) (h_loc_2624 x).2 (indexed_weight m k wd (r (h_loc_2624 x).1) μ i / measure_threshold (measure_index_bound m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_loc_18223, h_le_13⟩ := local_ball_parameter_bounds h_le_8075
  have h_loc_20383 : 0 ≤ wd := le_trans (by positivity) h_loc_18223
  have h_ne_zero_134 : 0 ≤ 200 * ℓ := by linarith [h_le_8075.1.log_bound_3]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_loc_19150 := product_le_global_bound h_le_8075
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_loc_19150
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_loc_16756 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_5952 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_loc_16756]; refine le_trans (le_of_eq ?_) h_loc_19150; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_loc_17243 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m)) ≤ 1 := by
      unfold conjugate_projector_intertwining; exact min_le_left _ _
    simpa using this
  have h_le_6905 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact h_le_13
  have height_bound_prod := FlatUltrafilterModel.BaseChangeCompatibility.witt_filtration_finset_prod (w := w) h_le_8075.ultrafilter_scale_of_bounds (n := 2 * m) (A := 2 ^ h) h_le_6905 (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => com_125.ArithmeticAverages.normalized_weight_bound_1 hT α a) h_loc_17243
    (h_le_8075.uniform_encoding_size_bounds hq h_le_8075.ultrascale_bounds _).1 H
  have hst : prime_family_estimate ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (conjugate_projector_intertwining (2 ^ h) x.1 (indexed_weight m k wd (r x.2) μ i / measure_threshold (measure_index_bound m))).toNNReal) := by
    refine local_ball_family_estimate h_le_8075 ?_ (fun _ _ x => com_125.ArithmeticAverages.normalized_weight_bound_1 hT x.2 x.1)
      (fun P x => h_loc_17243 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have twisted_real_part_cosine_bound := PrimeMeasure_5.reindex_prime_family (w := w) ((Equiv.prodComm _ _).trans h_loc_2624.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (conjugate_projector_intertwining (2 ^ h) (h_loc_2624 x).2 (indexed_weight m k wd (r (h_loc_2624 x).1) μ i / measure_threshold (measure_index_bound m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) height_bound_prod
  refine PrimeMeasure_5.base_change_compatibility_mono twisted_real_part_cosine_bound ?_ ?_
  · rw [h_loc_16756]
  · rw [h_loc_5952]

theorem local_ball_estimate_of_base_change (h_le_8075 : w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g Lp m (2 ^ h) k wd r iA is_term_binary_apply) (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : polynomial_scale_bound κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_loc_18223, h_le_13⟩ := local_ball_parameter_bounds h_le_8075
  have h_loc_20383 : 0 ≤ wd := le_trans (by positivity) h_loc_18223
  have h_le_7570 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [h_le_8075.1.log_bound_3])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_loc_19150 := product_le_global_bound h_le_8075
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_loc_2624, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_5952 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_loc_19150
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ h_le_13
  have hsg := FlatUltrafilterModel.BaseChangeCompatibility.prime_family_scale_bound (w := w) h_le_8075.ultrafilter_scale_of_bounds (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => com_125.ArithmeticAverages.tower_measure_profile_bound hT (h_loc_2624 x).1 (h_loc_2624 x).2)
    (fun x _ d μ => by exact_mod_cast com_125.ArithmeticAverages.measure_profile_le_one_1 _ Lp d μ)
    (h_le_8075.uniform_encoding_size_bounds hq h_le_8075.ultrascale_bounds σ).1 H
  refine PrimeMeasure_5.base_change_compatibility_mono hsg ?_ ?_
  · rw [hsum]
  · rw [h_loc_5952]

end local_section_analytic_derivative_condition

end ArithmeticAverages

end com_125.Field.Quantitative_1
