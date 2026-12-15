module

public import P.UltrascaleErrorBounds_M00077
public import P.ExistsAlgClosedValuationExtension_M88168
public import P.SquareCornerBounds_M67794
import P.NonnegativeFamilyBoundSmul_M33010
import P.NonnegativeFamilyBoundSum_M69900

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem moment_bound_at_large_rank {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {S G : ℝ} (hreg : UltrafilterScale sc.ω S G) (hST : S ≤ sc.T)
    (h_lt_141 : sc.e ≤ S⁻¹ ^ 14) (h_le_5070 : sc.τ ≤ local_component_lifting S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_mem_156 : NumberFieldApproximationData sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (h_loc_15676 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : RationalUltrascale) (h_loc_10146 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (lie_bracket_eq_zero_of_ne : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ local_component_lifting S) {R valuation_extension_condition_22 h_loc_17020 : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ h_loc_17020) (hε₁ : h_loc_17020 ≤ 1) (h_loc_16574 : 0 ≤ valuation_extension_condition_22)
    (h_le_4780 : valuation_extension_condition_22 ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * valuation_extension_condition_22) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_loc_17020 + 1 / S) ≤ 1)
    (h_loc_21504 : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.InvariantPairApproximation sc' q (coordinate_weight_family f h η α), w.uniform_pair_approximation J R valuation_extension_condition_22 h_loc_17020)
    (eva_108 : Nonempty (∀ α : Fin N × Fin k × Fin M, w.InvariantPairApproximation sc' q (coordinate_weight_family f h η α))) :
    w.BaseChangeCompatibility sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * valuation_extension_condition_22) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_loc_17020 + 1 / S) + 1 / S) := by
  classical
  have matrix_comparison_of_local_data : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_ne_zero_817 : 1 ≤ Fintype.card D := Fintype.card_pos
  have h_le_6723 : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h_le_8419 : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have h_loc_312 : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have h_ne_zero_819 : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply h_le_8419
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply h_le_8419
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply h_le_8419
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have h_loc_25213 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have ten_101 : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := h_loc_15676 P hP
      have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have tan_101 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log tan_101 ten_101
      _ ≤ S := hq
  have h_loc_15316 : EncodingSizeBounds sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, h_loc_15676⟩
  have h_loc_21331 : EncodingSizeBounds sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, h_loc_15676⟩
  have finite_criterion_of_specialization : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
    intro g j μ
    unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs <;> simp
  have h_le_3715 : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), coordinate_weight_family f h η β j μ ≤ 1 :=
    fun β j μ => finite_criterion_of_specialization _ j μ
  have h_loc_482 : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), local_weight_1 (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold local_weight_1
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => finite_criterion_of_specialization _ j μ).trans (by simp)
  have h_loc_8933 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h_le_6723) (by norm_num)
  have h_loc_20812 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • local_section_transform_1 (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • local_section_transform_1 (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * coordinate_weight_family f h η β j μ + local_weight_1 (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * coordinate_weight_family f h η β j μ + local_weight_1 (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (h_le_3715 β j μ)) (h_loc_482 β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * coordinate_weight_family f h η β j μ + local_weight_1 (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul h_loc_8933 h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have h_loc_8222 : prime_family_estimate sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • coordinate_weight_family f h η α) := by
    refine ⟨fun P _ => ⟨fun α => ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (ArithmeticMatrixMeasure.coordinate_weight_family_bound h_mem_156 α) c₀,
      fun α m μ => ?_⟩, h_ne_zero_819, h_loc_25213⟩
    have e : ((c₀ • coordinate_weight_family f h η α) m μ : ℝ) = c₀ * coordinate_weight_family f h η α m μ := rfl
    have h1 : (coordinate_weight_family f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_le_3715 α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (coordinate_weight_family f h η α m μ), NNReal.coe_nonneg c₀]
  have h_loc_2981 : prime_family_estimate sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (ArithmeticMatrixMeasure.sign_order_family_bound
      (ArithmeticMatrixMeasure.coordinate_weight_family_bound h_mem_156 ν.1) (ArithmeticMatrixMeasure.local_weight_nonnegative_1 h_mem_156 ν.1.1) ν.2.1) c₀,
      fun ν m μ => h_loc_20812 ν.1 ν.2.1 m μ⟩, hσ, h_loc_25213⟩
  obtain ⟨J⟩ := eva_108
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have h_loc_17017 : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : prime_family_estimate sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => coordinate_weight_family f h η α) := by
    rw [h_loc_10146, hn']
    refine ⟨fun P _ => ⟨fun α => ArithmeticMatrixMeasure.coordinate_weight_family_bound h_mem_156 α, fun α m μ => ?_⟩, h_ne_zero_819, h_loc_25213⟩
    have : (coordinate_weight_family f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_le_3715 α m μ
    linarith
  have h_loc_4263 : EncodingSizeBounds sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [h_loc_10146, hn']; exact h_loc_21331
  have h_loc_13664 : UltrafilterScale sc'.ω S G := by rw [h_loc_10146]; exact hreg
  have Hp := finite_residue_family_estimate_2 (w := w) (sc := sc') h_loc_13664 hT' lie_bracket_eq_zero_of_ne hτ' h_loc_4263 hst' J hR h_le_4780 hε hε₁ (h_loc_21504 J) h_loc_17017
  rw [h_loc_10146, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with h_arg_4937
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨exists_alg_closed_valuation_extension x.1.1 x.1.2 x.2 matrix_comparison_of_local_data, valuation_extension_injective x.1.1 x.1.2 x.2 matrix_comparison_of_local_data⟩ with h_loc_6245
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have h_loc_22656 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [h_arg_4937, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [h_loc_22656]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := h_le_8419 _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [h_loc_22656]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos h_ne_zero_817 (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * valuation_extension_condition_22) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have bra_100 : h_loc_17020 + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ h_loc_17020 + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • coordinate_weight_family f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (exists_alg_closed_valuation_extension y.1 y.2 c matrix_comparison_of_local_data) (fun α => c₀ • coordinate_weight_family f h η α) 0 ν =
          c₀ • Function.extend (exists_alg_closed_valuation_extension y.1 y.2 c matrix_comparison_of_local_data) (coordinate_weight_family f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, h_arg_4937, Finset.sum_sigma]
    simp only [h_loc_6245, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (exists_alg_closed_valuation_extension y.1 y.2 c matrix_comparison_of_local_data) (coordinate_weight_family f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then local_section_transform_1 (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, sum_extend_relation_terms]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : prime_family_estimate sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • coordinate_weight_family f h η α) 0) :=
    by rw [key]; exact h_loc_2981
  have finite_place_sum : w.BaseChangeCompatibility sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • coordinate_weight_family f h η α) 0)
      (fun _ => q) (s.card * (c₀ * valuation_extension_condition_22) + S ^ 30) (s.card * (h_loc_17020 + 1 / S) + 1 / S) :=
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.BaseChangeCompatibility.ultrafilter_scale_embedding_bound (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) h_loc_15316 h_loc_8222
      hsum hBs bra_100 Hp
  rw [← hcs]
  rw [key] at finite_place_sum
  exact finite_place_sum

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
