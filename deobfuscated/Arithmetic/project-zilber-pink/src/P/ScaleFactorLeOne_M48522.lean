module
public import P.NonnegativeFamilyBoundZero_M75994
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.GaloisMeasureCondition_M50202
public import P.AuxiliaryParameterLeQuarter_M40322
public import P.ThresholdNonneg_M81228

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

private theorem measurable_scale_factor (k : ℕ) (lam : ℝ) : Measurable (com_125.scale_factor k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

private theorem scale_factor_le_one_2 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (homogeneous_pred : 0 < lam) (μ : ℝ) :
    com_125.scale_factor k lam μ ≤ 1 := by
  unfold com_125.scale_factor
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) homogeneous_pred.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right homogeneous_pred]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

private theorem auxiliary_weight_le_quarter {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (homogeneous_pred : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((RealMeasure_1.exists_uniform_auxiliary_parameters (com_125.scale_factor k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)]
  exact RealMeasure_1.auxiliary_parameter_le_quarter_1 (scale_factor_le_one_2 hk homogeneous_pred μ) he N m

private theorem auxiliary_scale_family_bound {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (homogeneous_pred : 0 < lam) {D n : ℕ}
    (hD : 1 ≤ D) (h_exists_127 : D ≤ n) (N : ℕ) : nonnegative_function_family_bound n (com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (RealMeasure_1.measurable_auxiliary_parameter (measurable_scale_factor k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (RealMeasure_1.auxiliary_parameter_le_quarter_1 (scale_factor_le_one_2 hk homogeneous_pred μ) he N m)
  · exact Real.toNNReal_le_toNNReal (RealMeasure_1.auxiliary_parameters_antitone he N (Nat.le_succ m))
  · funext μ
    show (RealMeasure_1.exists_uniform_auxiliary_parameters (com_125.scale_factor k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [RealMeasure_1.auxiliary_parameter_eq_zero (scale_factor_le_one_2 hk homogeneous_pred μ) hD N (h_exists_127.trans hm), Real.toNNReal_zero]

private theorem family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem family_bound_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) :
    nonnegative_function_family_bound n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_arg_5693, h_loc_21498⟩ := ha
  obtain ⟨dedekind_bound_of_eliminant, ⟨B, hB⟩, h_arg_14130, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (dedekind_bound_of_eliminant m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_arg_5693 m μ) (h_arg_14130 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_loc_21498 m hm, hbz m hm, add_zero]

private theorem nonnegative_family_bound_smul_6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) :
    nonnegative_function_family_bound n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, h_arg_5693, h_loc_21498⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (h_arg_5693 m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, h_loc_21498 m hm, _root_.smul_zero]

private theorem family_bound_sum {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ B ∈ s, nonnegative_function_family_bound n (a B)) : nonnegative_function_family_bound n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact family_bound_zero_1 n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact family_bound_add (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

private theorem prime_family_const {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : nonnegative_function_family_bound n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    prime_family_estimate ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

private theorem mul_log_prime_le_1 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L}
    {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : w.EncodingSizeBounds ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have h_loc_3991 : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  have h_loc_5769 : (Fintype.card w.D : ℝ) * Real.log (q : ℝ) ≤ S := (hq ()).1
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := (one_le_pow₀ hP1).trans h1
  have hle_124 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg tangent_size_one_of_height_axioms
  have eva_108 : Nonempty w.D := Module.Basis.index_nonempty w.ω
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.mpr eva_108
  have hlq : Real.log (q : ℝ) ≤ S := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem exists_weighted_measure_parameters (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : galois_measure_condition L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → w.parameter_size_condition ω Y (S ^ c)⁻¹ → 2 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → Real.log G ≤ iterated_ratio_closure →
    Real.log Y ≤ iterated_ratio_closure → (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → w.EncodingSizeBounds ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * iterated_ratio_closure ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * iterated_ratio_closure ^ c) ≤ G →
    w.BaseChangeCompatibility ω S n
      (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * iterated_ratio_closure ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G iterated_ratio_closure z Y n k q _ s lam D N wt hreg extension_size_le h_loc_5707 hL h_loc_3728 h_loc_10339 h_loc_10063 hn hk hq hz h_loc_22856 h_mem_158 hs hB h_loc_10212
    h_loc_14233
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have val_151 : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast val_151
  have homogeneous_pred : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right matrix_comparison_of_local_data).mp (lt_of_lt_of_le (pow_pos (mul_pos matrix_comparison_of_local_data hS0) c) (hB B hBs).2.2.2.1)
  have hnl := mul_log_prime_le_1 hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have h_mem_635 : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, nonnegative_function_family_bound n (com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) :=
    fun B hBs => auxiliary_scale_family_bound val_151 (homogeneous_pred B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have h_mem_935 : ∀ B ∈ s, ∀ m μ,
      (com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B := fun B hBs m μ => by
    have h := auxiliary_weight_le_quarter val_151 (homogeneous_pred B hBs) (D B) (N B) m μ
    have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
    linarith
  have h_le_5601 : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans h_loc_10212
  have h_mem_1458 : ∀ B ∈ s, prime_family_estimate ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine prime_family_const (nonnegative_family_bound_smul_6 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (h_mem_935 B hBs m μ) (NNReal.coe_nonneg _)).trans (h_le_5601 B hBs)
  have h_loc_5629 : ∀ B ∈ s, w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (wt B * (N B * lam B * z * iterated_ratio_closure ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, h_exists_127, hN, exists_compatible_local_transform, h_loc_2689, h_loc_18329, h_loc_23872, hwe, h_loc_18399⟩ := hB B hBs
    have h1 := hc w ω β S G iterated_ratio_closure z (lam B) Y n (D B) (N B) k q hreg extension_size_le h_loc_5707 hL h_loc_3728 h_loc_10339 h_loc_10063 hD h_exists_127 hn hN hk
      exists_compatible_local_transform h_loc_2689 h_loc_18329 hq hz h_loc_22856 h_mem_158
    have ha : prime_family_estimate ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) :=
      prime_family_const (hst B hBs) (fun m μ => by linarith [h_mem_935 B hBs m μ, h_mem_635 B hBs]) hS1 hnl
    have hca : prime_family_estimate ω S n (wt B • fun (_ : Nat.Primes) (_ : Unit) =>
        com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) :=
      h_mem_1458 B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact h_mem_635 B hBs
    exact com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.smul hreg ha h_loc_23872 hca hq h_loc_18399 he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have h_mem_2023 : prime_family_estimate ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine prime_family_const
      (family_bound_sum s fun B hBs => nonnegative_family_bound_smul_6 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) h_loc_10212
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h_mem_935 B hBs m μ) (NNReal.coe_nonneg _)
  have h_lt_646 : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * iterated_ratio_closure ^ c) ≤ G := fun B hBs => by
    have h_loc_8439 : 0 ≤ z := by linarith
    have h_lt_325 : 0 ≤ iterated_ratio_closure ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * iterated_ratio_closure ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (homogeneous_pred i hi).le) h_loc_8439) h_lt_325)) hBs).trans h_loc_14233
  have hsum := com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.pol_100 hreg s hs (β := β)
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * iterated_ratio_closure ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    h_mem_1458 h_mem_2023 hq h_lt_646 h_loc_14233 (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) h_loc_5629
  rw [← heq]
  exact hsum

end com_125.Field.Quantitative_1
