module

public import P.SquareCornerBounds_M67794
public import P.ConcatenateIntervalsBound_M72443

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldHaar

theorem nonnegative_family_bound_sum_1 {n : ℕ} {σ : Type} (s : Finset σ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i)) :
    nonnegative_function_family_bound n (∑ i ∈ s, a i) := by
  have exi_115 : ∀ m μ, (∑ i ∈ s, a i) m μ = ∑ i ∈ s, a i m μ := fun m μ => by
    simp only [Finset.sum_apply]
  refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
  · have e : (∑ i ∈ s, a i) m = fun μ => ∑ i ∈ s, a i m μ := funext (exi_115 m)
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (ha i).1 m
  · choose B hB using fun i => (ha i).2.1
    exact ⟨∑ i ∈ s, B i, fun m μ => by
      rw [exi_115]
      exact Finset.sum_le_sum fun i _ => hB i m μ⟩
  · rw [exi_115, exi_115]
    exact Finset.sum_le_sum fun i _ => (ha i).2.2.1 m μ
  · funext μ
    rw [exi_115, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(ha i).2.2.2 m hm, Pi.zero_apply]

theorem refined_approximation_affine_relations {g : ℤ → ℕ} {n : ℕ} {β₀ η : ℝ} (hη : 0 < η) (hle : ∀ τ, g τ ≤ n)
    (hsupp : ∀ τ, g τ ≠ 0 → 0 ≤ τ ∧ (τ + 1) * η ≤ β₀) : (RootEnumerationCertificate.exists_refined_invariant_approximation g).AffineRelationSystem n 0 ⌈β₀ / η⌉ := by
  refine ⟨fun τ a b hab => ?_, fun j τ => ?_, fun j τ hj => ?_, fun j τ eva_108 => ?_⟩
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> first | exact le_rfl | exact zero_le_one
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    exact if_neg (by have := hle τ; omega)
  · have hg : g τ ≠ 0 := by
      intro h0
      apply eva_108
      simp only [RootEnumerationCertificate.exists_refined_invariant_approximation, h0]
      exact if_neg (Nat.not_lt_zero _)
    obtain ⟨h0, h1⟩ := hsupp τ hg
    have h2 : ((τ : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hη).2 h1
    have h3 : (((τ + 1 : ℤ)) : ℝ) ≤ ((⌈β₀ / η⌉ : ℤ) : ℝ) := by
      push_cast
      exact h2.trans (Int.le_ceil _)
    have h4 : τ + 1 ≤ ⌈β₀ / η⌉ := by exact_mod_cast h3
    exact ⟨h0, by omega⟩

end NumberFieldHaar

open NumberFieldHaar

theorem coordinate_weight_binary {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    coordinate_weight_family f h η β j μ = 0 ∨ coordinate_weight_family f h η β j μ = 1 := by
  unfold coordinate_weight_family RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem coordinate_weight_support_2 (hW : com_125.pri_102) {ω : indexed_polynomial_family_parameter_condition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : NumberFieldApproximationData ω n k f β₀ h η)
    {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) (eva_108 : coordinate_weight_family f h η β j μ ≠ 0) :
    μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ) ∧ h ≤ μ ∧ μ ≤ 1.4 * h := by
  obtain ⟨hh, hη, -, -, h_mem_156, hβ₀, h1, h_le_2847⟩ := hw
  obtain ⟨-, hS⟩ := h_mem_156 β.1
  have hμ : 0 < μ := by
    by_contra hμ
    apply eva_108
    simp [coordinate_weight_family, RootEnumerationCertificate.concatenate_intervals, hμ]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (μ / h) / η := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have hj : j < f β.1 τ - (β.2.1 : ℕ) := by
    by_contra hj
    apply eva_108
    simp only [coordinate_weight_family, RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation, if_pos hμ, ← hx, ← hτ]
    exact if_neg hj
  obtain ⟨h0, hle⟩ := hS τ (by omega)
  have hc : ((⌈x⌉ : ℤ) : ℝ) = (τ : ℝ) + 1 := by
    rw [hτ]
    push_cast
    ring
  have hxpos : 0 < x := Int.ceil_pos.1 (by omega)
  have h_le_3077 : x * η ≤ β₀ :=
    calc x * η ≤ ((⌈x⌉ : ℤ) : ℝ) * η := mul_le_mul_of_nonneg_right (Int.le_ceil x) hη.le
      _ = ((τ : ℝ) + 1) * η := by rw [hc]
      _ ≤ β₀ := hle
  have exh_100 : x * η = Real.log (μ / h) := by
    rw [hx]
    exact div_mul_cancel₀ _ hη.ne'
  have hq : 0 < μ / h := div_pos hμ hh
  have h_loc_9606 : 0 < Real.log (μ / h) := exh_100 ▸ mul_pos hxpos hη
  have hgt : 1 < μ / h := by
    have e := Real.exp_lt_exp.2 h_loc_9606
    rwa [Real.exp_zero, Real.exp_log hq] at e
  have h_loc_12434 : h < μ := (one_lt_div hh).1 hgt
  have h_le_3817 : Real.log (μ / h) ≤ Real.log 1.4 := by
    have e := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    have e2 : (1 : ℝ) / 100 ≤ 1 - (1.4 : ℝ)⁻¹ := by norm_num
    linarith
  have height_linear_forms_le : μ / h ≤ 1.4 := (Real.log_le_log_iff hq (by norm_num)).1 h_le_3817
  have h_loc_20714 : μ ≤ 1.4 * h := (div_le_iff₀ hh).1 height_linear_forms_le
  have h_loc_15897 := h_le_2847 P hP
  rw [hW.1]
  exact ⟨⟨by linarith, by linarith⟩, h_loc_12434.le, h_loc_20714⟩

theorem coordinate_weight_add_local {ω : indexed_polynomial_family_parameter_condition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : NumberFieldApproximationData ω n k f β₀ h η) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    coordinate_weight_family f h η β j μ + local_weight_1 (n := k) f h η β.1 (j + 1) μ ≤ local_weight_1 (n := k) f h η β.1 j μ := by
  obtain ⟨-, -, -, -, h_mem_156, -⟩ := hw
  obtain ⟨hF, -⟩ := h_mem_156 β.1
  have hβ := β.2.1.isLt
  by_cases hμ : 0 < μ
  · simp only [coordinate_weight_family, local_weight_1, Finset.sum_apply, RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation, hμ, ↓reduceIte]
    generalize ⌈Real.log (μ / h) / η⌉ - 1 = τ
    have h_loc_1880 := hF τ
    have split : ∀ x : Fin k, (if j < f β.1 τ - (x : ℕ) then (1 : ℝ≥0) else 0) =
        (if j + 1 < f β.1 τ - (x : ℕ) then 1 else 0) + (if f β.1 τ - (x : ℕ) = j + 1 then 1 else 0) := by
      intro x
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, add_comm]
    refine add_le_add le_rfl ?_
    split_ifs with hj
    · have hk : f β.1 τ - j - 1 < k := by omega
      have key : (1 : ℝ≥0) = (fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
          ⟨f β.1 τ - j - 1, hk⟩ := by
        show (1 : ℝ≥0) = if f β.1 τ - (f β.1 τ - j - 1) = j + 1 then 1 else 0
        rw [if_pos (by omega)]
      exact le_trans (le_of_eq key) (Finset.single_le_sum
        (f := fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    · exact zero_le
  · simp [coordinate_weight_family, local_weight_1, Finset.sum_apply, RootEnumerationCertificate.concatenate_intervals, hμ]

theorem coordinate_weight_family_bound {ω : indexed_polynomial_family_parameter_condition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : NumberFieldApproximationData ω n k f β₀ h η)
    (β : Fin N × Fin k × Fin M) : nonnegative_function_family_bound n (coordinate_weight_family f h η β) := by
  obtain ⟨-, hη, -, analytic_bound_of_normalizer_reduction, h_mem_156, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_mem_156 β.1
  exact RootEnumerationCertificate.concatenate_intervals_bound_1 (refined_approximation_affine_relations hη (fun τ => by have := hF τ; omega)
    (fun τ eva_108 => hS τ (by omega))) h η

theorem local_weight_nonnegative_1 {ω : indexed_polynomial_family_parameter_condition} {n k N : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : NumberFieldApproximationData ω n k f β₀ h η)
    (t : Fin N) : nonnegative_function_family_bound n (local_weight_1 (n := k) f h η t) := by
  obtain ⟨-, hη, -, analytic_bound_of_normalizer_reduction, h_mem_156, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_mem_156 t
  exact nonnegative_family_bound_sum_1 _ _ fun k' => RootEnumerationCertificate.concatenate_intervals_bound_1 (refined_approximation_affine_relations hη (fun τ => by have := hF τ; omega)
    (fun τ eva_108 => hS τ (by omega))) h η

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
