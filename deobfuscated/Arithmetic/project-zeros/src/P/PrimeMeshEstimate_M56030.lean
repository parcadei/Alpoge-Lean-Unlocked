module

public import P.Core_M03152

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Classical in
theorem prime_mesh_estimate {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (h_loc_7175 : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (analytic_bound_of_normalizer_reduction : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ threshold_index_pairs k r D (64 * k) → A x τ = coordinate_weight_family f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ threshold_index_pairs k r D (64 * k) → τ' ≠ τ →
      A x τ' = RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ threshold_index_pairs k r D (64 * k) →
      A x τ' = RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k)
        (indexed_sign_order (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, com_125.Cone.subspace_comparison p n
        (slice D (64 * k) (indexed_sign_order (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : discretized_profile (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [discretized_profile]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ szp_100
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := szp_100 _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ com_125.Cone.subspace_comparison p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have homogeneous_component_eq_self_1 : ∀ a : ℕ → ℝ → ℝ≥0, com_125.Cone.subspace_comparison p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [Ari_102.Pri_101.summable_on_cone_of_polynomial_bound]
  have h_loc_5629 : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      com_125.Cone.subspace_comparison p n (slice D (64 * k) (indexed_sign_order (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        com_125.Cone.subspace_comparison p n (slice D (64 * k) (indexed_sign_order (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ threshold_index_pairs k r D (64 * k)
    · have hx' := hx
      simp only [threshold_index_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          coordinate_weight_slice_bound f h_mem_156 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', homogeneous_component_eq_self_1]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          indexed_coordinate_slice_estimate f h_mem_156 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, com_125.Cone.subspace_comparison p n
          (slice D (64 * k) (indexed_sign_order (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => h_loc_5629 x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, com_125.Cone.subspace_comparison p n
          (slice D (64 * k) (indexed_sign_order (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ h_arg_3846 : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => com_125.Cone.subspace_comparison p n
          (slice D (64 * k) (indexed_sign_order (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (integer_count_scale_estimate f h_mem_156 hβ₀ hh hη hr hk y.1 _ hD h_loc_7175 p n analytic_bound_of_normalizer_reduction).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
