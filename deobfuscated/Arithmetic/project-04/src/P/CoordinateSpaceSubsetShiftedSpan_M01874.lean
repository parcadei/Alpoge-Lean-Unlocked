import P.SumNormSqUnit_M34330
import P.FiniteSpanOfRestriction_M34655

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialSubspaceMeasures

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem coordinate_space_subset_shifted_span (map_tensor_action_1 : meromorphic_differential_condition_1) (hU : U.radial_contraction_condition) (φ : X → ℝ) : U.derivation_coordinate_valuation φ ⊆ U.exists_spanning_families_of_power_bound (φ + (n + 1 : ℝ) • U.α) := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, ?_⟩
  have hfin := (map_tensor_action_1 n X U hU).2.2.2
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hx := hC x x.2.1
  have analytic_geometry : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) (Real.exp_pos _)
  beta_reduce
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul analytic_geometry]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem discriminant_power_spanning_bound (local_congruence_of_intertwining : meromorphic_differential_condition) (exists_uniform_valuation_bound_of_is_algebraic : analytic_measure_condition) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) : ∃ a b c e : ℕ, ∀ (s : ℝ) (k : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.exists_spanning_families_of_power_bound (s • φ),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k + e) * f x) ∈ U.derivation_coordinate_valuation (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨a, b, hab⟩ := discriminant_pow_mul_mem local_congruence_of_intertwining hU hφ
  obtain ⟨e, c, normalized_weight_parameter_eq⟩ := exists_uniform_valuation_bound_of_is_algebraic n X U Unit (fun _ => φ) hU fun _ => hφ
  refine ⟨a, b, c, e, fun s k hs hk f hf => ?_⟩
  have h := hab s k c hs hk _
    (normalized_weight_parameter_eq (s • φ) (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self ()))) f hf)
  simpa only [pow_add, mul_assoc] using h

private theorem choose_ceil_mul_le_pow (b c n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ (2 * b + c + n) ^ n * s ^ n := by
  have hceil : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have h : ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ ((b * ⌈s⌉₊ + c + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow _ _
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end PolynomialSubspaceMeasures

theorem analytic_differentiability_condition_17 : analytic_growth_condition_12 := by
  intro sh map_tensor_action_1 local_congruence_of_intertwining be exists_uniform_valuation_bound_of_is_algebraic map_mul_epsilon_eq n X _ U hU
  have hα := PolynomialSubspaceMeasures.coordinate_space_dimension_bound sh map_tensor_action_1 be map_mul_epsilon_eq hU
  refine ⟨fun m => (hα m).2, fun φ hφ => ?_⟩
  obtain ⟨a, b, c, e, hadj⟩ := PolynomialSubspaceMeasures.discriminant_power_spanning_bound local_congruence_of_intertwining exists_uniform_valuation_bound_of_is_algebraic hU hφ
  obtain ⟨a', b', hbdd⟩ := PolynomialSubspaceMeasures.discriminant_pow_mul_mem local_congruence_of_intertwining hU hφ
  have hΔ : ∀ k : ℕ, ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ^ k ≠ 0 := fun k x hx => pow_ne_zero _ (hU.2.1 x hx)
  have h_loc_3529 := fun f (hf : f ∈ U.exists_spanning_families_of_power_bound φ) => hadj 1 1 zero_le_one (by simp) f (by rwa [one_smul])
  have h_loc_9277 := fun f (hf : f ∈ U.derivation_coordinate_valuation φ) => hbdd 1 1 0 zero_le_one (by simp) f (by simpa using hf)
  refine ⟨(PolynomialSubspaceMeasures.finite_span_of_restriction (hΔ _) (fun f hf => hf.2.1) h_loc_3529 (hα _).1).1,
    (PolynomialSubspaceMeasures.finite_span_of_restriction (hΔ _) (fun f hf => hf.2.1) h_loc_9277 (hα _).1).1, ?_,
    PolynomialSubspaceMeasures.coordinate_space_subset_shifted_span map_tensor_action_1 hU φ, U.finrank_adjoin_le_card_of_galois_labels * (2 * b + c + n) ^ n, fun s hs => ?_⟩
  · rintro f (hf | hf)
    · exact PolynomialSubspaceMeasures.differentiable_of_coordinate_bound hf.1 (h_loc_3529 f hf)
    · exact PolynomialSubspaceMeasures.differentiable_of_coordinate_bound hf.1 (h_loc_9277 f hf)
  · have h := (PolynomialSubspaceMeasures.finite_span_of_restriction (hΔ _) (fun f hf => hf.2.1)
      (hadj s ⌈s⌉₊ (zero_le_one.trans hs) (Nat.le_ceil s)) (hα _).1).2.trans (hα _).2
    calc (dim (U.exists_spanning_families_of_power_bound (s • φ)) : ℝ) ≤ U.finrank_adjoin_le_card_of_galois_labels * ((b * ⌈s⌉₊ + c + n).choose n : ℝ) := by exact_mod_cast h
      _ ≤ U.finrank_adjoin_le_card_of_galois_labels * ((2 * b + c + n) ^ n * s ^ n) :=
        mul_le_mul_of_nonneg_left (PolynomialSubspaceMeasures.choose_ceil_mul_le_pow b c n hs) (Nat.cast_nonneg                 _)
      _ = _ := (mul_assoc _ _ _).symm

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
