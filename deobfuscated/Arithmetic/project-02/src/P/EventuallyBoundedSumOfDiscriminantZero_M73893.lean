import P.InvNeAddOfSmall_M86992
import P.ConstantZeroLocusEstimate_M89383

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableContinuousMaps
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem eventually_sum_roots_log_error_le {e : ℕ} (he : 0 < e) {u : ℂ → ℝ} {a c : ℝ}
    (hu : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |u s - a * Real.log (‖s‖ ^ 2)| ≤ c) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), |∑ s ∈ Polynomial.nthRootsFinset e t, u s - a * Real.log (‖t‖ ^ 2)| ≤ e * c := by
  obtain ⟨ρ, hA, hρ⟩ := ((directional_order_condition.eventually_meromorphic_domain_subset he hu).and self_mem_nhdsWithin).exists
  filter_upwards [directional_order_condition.meromorphic_domain_mem_punctured one_pos hρ] with t ht
  have hcard := directional_order_condition.card_nth_roots_finset_complex he ht.1
  have lie_bracket_eq_zero_of_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have hsum : a * Real.log (‖t‖ ^ 2) = ∑ s ∈ Polynomial.nthRootsFinset e t, a * Real.log (‖s‖ ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => a * Real.log (‖t‖ ^ 2) / e) fun s hs => by
      rw [← (Polynomial.mem_nthRootsFinset he t).1 hs, norm_pow, pow_right_comm, Real.log_pow _ e]
      field_simp]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ lie_bracket_eq_zero_of_ne]
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun s hs => hA ?_).trans_eq ?_)
  · have hs' := (Polynomial.mem_nthRootsFinset he t).1 hs
    refine ⟨fun h0 => ht.1 (by rw [← hs', h0, zero_pow he.ne']), ?_⟩
    rw [← norm_pow, hs']
    simpa using ht.2
  · rw [hcard, nsmul_eq_mul]

theorem eventually_bounded_sum_of_discriminant_zero (h : C.boundary_chart_condition β e σ r) {φ : X → ℝ} {a : Fin k → ℝ}
    (ha : ∀ i, complex_pullback_growth_condition (σ i) φ (a i)) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    |∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => meromorphic_factor b 1 t), φ x - (∑ i with β i = b, a i) * Real.log (‖t‖ ^ 2)| ≤ c := by
  choose c hc using ha
  refine ⟨∑ i with β i = b, e i * c i, ?_⟩
  filter_upwards [directional_order_condition.meromorphic_domain_mem_punctured one_pos h.1,
    eventually_all.2 fun i => eventually_sum_roots_log_error_le (h.2.2.1 i).1 (hc i)] with t ht hi
  rw [directional_order_condition.fiber_finsum_meromorphic_factor h hb ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

theorem exists_uniform_fiber_sum_bound (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {φ : X → ℝ} (hφ : ContinuousOn φ C.Ω) :
    ∃ c, ∀ z ∈ K, |∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => z), φ x| ≤ c :=
  hK.exists_bound_of_continuousOn ((continuous_fiber_sum sh hC hφ).comp
    (f := fun (z : ℂ) (_ : Fin 1) => z) (by fun_prop) hΔ)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableContinuousMaps
