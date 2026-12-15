module
public import P.NonnegativeFamilyBoundZero_M75994
public import P.GaloisMeasureCondition_M45469
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.EvalWeightedHomogeneousScale_M55214
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimeFamilyEstimate_M49943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

private lemma balanced_indices_estimate_le_one (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : bal_100 j I m μ ≤ 1 := by
  unfold bal_100
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma balanced_estimate_empty (j : ℕ) : bal_100 j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold bal_100
  split_ifs <;> simp

private lemma measurable_balanced_estimate (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (bal_100 j I m) := by
  unfold bal_100
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma balanced_estimate_succ_le (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : bal_100 j I (m + 1) μ ≤ bal_100 j I m μ := by
  unfold bal_100
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma bounded_sum_balanced_estimates {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    nonnegative_function_family_bound n (∑ d ∈ s, bal_100 (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => bal_100 (j d) (I d) m μ)
      (fun d hd => measurable_balanced_estimate (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, bal_100 (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => balanced_indices_estimate_le_one _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => balanced_estimate_succ_le _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [bal_100, this]

private lemma mul_log_prime_le_encoding_size_1 {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (h_loc_15316 : EncodingSizeBounds ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨exh_100, hq⟩ := h_loc_15316 ()
  have h4 := hq P hP
  have h_lt_117 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have h_mem_1963 : (0 : ℝ) < (P : ℝ) ^ n := pow_pos h_lt_117 n
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log h_mem_1963 hle
    _ ≤ S := exh_100

private lemma parameter_bound_mono {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem exists_galois_measure_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : galois_measure_condition_1 L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ T → 100 ≤ T → T ^ c ≤ S → w.parameter_size_condition ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.EncodingSizeBounds ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, bal_100 (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q tan_101 p hreg extension_size_le hT hTS h_loc_5707 h_loc_24771 hn1 hnS hp0 hmono exists_square_parameter_configuration measure_bound_1 h_arg_5158 h_le_3471 h_loc_17165 h_loc_15316 hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have h_le_8094 : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have h_loc_18989 : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with h_arg_4937
  have h_ne_zero_1277 : s ⊆ Finset.range n := Finset.filter_subset _ _
  have h_le_4726 : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => bal_100 (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with h_arg_1638
  have hme_102 : (0 : ℝ) < T ^ c := pow_pos adj_101 c
  have h_loc_16784 : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := h_loc_18989 (d + 1) (by simp at hd; omega)
    positivity
  have h_loc_23497 := mul_log_prime_le_encoding_size_1 (by linarith) h_loc_15316.exists_derivation_over_algebraic_extension
  have h_loc_4346 : ∀ t ⊆ Finset.range n, prime_family_estimate ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, h_loc_23497⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, bal_100 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [h_arg_1638, Finset.sum_apply]
      rw [this]
      exact bounded_sum_balanced_estimates t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, h_arg_1638]
          exact Finset.sum_le_sum fun d _ => balanced_indices_estimate_le_one _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have bounded_field_representation_one : ∀ d ∈ s, prime_family_estimate ω S n (a d) := by
    intro d hd
    have := h_loc_4346 {d} (by simpa using h_ne_zero_1277 hd)
    simpa using this
  have h_loc_8839 : ∀ d ∈ s, w.BaseChangeCompatibility ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using h_ne_zero_1277 hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := h_le_8094 (d + 1) (by omega)
    have h_le_4136 : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := h_loc_18989 (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have h_loc_13118 : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg extension_size_le hT hTS h_loc_5707 h_loc_24771 (by omega) (by omega)
      (h_loc_18989 d (by omega)) (exists_square_parameter_configuration d hdn) hlt (h_le_4136.trans measure_bound_1) (h_le_4136.trans h_arg_5158)
      ((mul_le_mul_of_nonneg_left h_le_4136 h_loc_13118).trans h_le_3471) h_loc_17165
  have h_loc_16756 : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg h_ne_zero_1277 (fun d hd _ => h_loc_16784 d hd)
  have h_loc_21124 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.pol_100 hreg s ((by exact_mod_cast h_le_4726 : (s.card : ℝ) ≤ n).trans hnS) bounded_field_representation_one
    (h_loc_4346 s h_ne_zero_1277) h_loc_15316 (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum h_loc_16784 (h_ne_zero_1277 hd)).trans hG) (h_loc_16756.trans hG)
    (fun _ _ => h_loc_21124) h_loc_8839
  have extended_function_family : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, bal_100 (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, h_arg_1638, h_arg_4937]
    symm
    refine Finset.sum_filter_of_ne fun d _ eva_108 => ?_
    by_contra hlt
    apply eva_108
    rw [Set.Ioc_eq_empty hlt, balanced_estimate_empty]
  rw [extended_function_family]
  refine parameter_bound_mono hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_4726) (inv_nonneg.mpr adj_101.le)
  linarith

end com_125.Field.Quantitative_1
