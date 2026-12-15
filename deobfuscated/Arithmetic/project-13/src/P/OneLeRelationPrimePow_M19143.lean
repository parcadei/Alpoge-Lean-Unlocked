module

public import P.OneLeValuationOfIntegralRatios_M06566

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weighted_span_value_one (p : ℕ) (a : PolynomialElimination_2.Mat_100 dep) : PolynomialElimination_2.weighted_span_value p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [PolynomialElimination_2.weighted_span_value, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem mem_homogeneous_system_iff {p : ℕ} {N : ℝ} {a : PolynomialElimination_2.Mat_100 dep} :
    a ∈ homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ PolynomialElimination_2.weighted_span_value p 1 a < N := by
  rw [weighted_span_value_one]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem equivariant_map_of_integral_condition {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : EquivariantDomainMap (0 : B → ℝ) c N = bounded_real_vectors B N := by
  ext x
  simp [bounded_real_vectors, EquivariantDomainMap, hc]

variable (S : LocalMatrixApproximation dep)

theorem one_le_relation_prime_pow (β : PolynomialElimination_2.RelationTerm dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem epsilon_le_one : S.P.ε ≤ 1 := by
  have h := S.ok.epsilon_le_one_div_hundred
  have hb : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem card_relation_terms_mul_epsilon_le : Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]

theorem rank_mul_box_volume_le : S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  have h := (abs_le.1 S.volume_error_bound).1
  have h₀ : 0 ≤ S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (card_relation_terms_mul_epsilon_le S) h₀
  nlinarith

theorem exists_volume_card_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : LocalMatrixApproximation dep,
    S.polynomial_measure_constant_2 * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤
        (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.polynomial_measure_constant_2 * ((1 + C * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)) := by
  obtain ⟨C, hC, exists_eval_growth_lipschitz⟩ := exists_bounded_vector_volume_estimate (PolynomialElimination_2.RelationTerm dep)
  set b : ℝ := ((Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℕ) : ℝ)
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC analytic_polynomial_condition_of_special_linear, fun S => ⟨volume_le_card (one_le_relation_prime_pow S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.period_index_pos
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.discriminant_eq ▸ S.eight_le_delta
  have h_le_3292 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_le_245 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_le_3292.trans (card_relation_terms_mul_epsilon_le S))
    linarith
  refine (weighted_volume_bound (one_le_relation_prime_pow S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [equivariant_map_of_integral_condition (by positivity)]
  refine mul_le_mul_of_nonneg_left ((exists_eval_growth_lipschitz _ _ hN analytic_polynomial_condition_of_special_linear h_le_245).1.trans ?_) S.measure_parameter_pos.le
  rw [mul_assoc]
  gcongr

theorem exists_auxiliary_volume_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : LocalMatrixApproximation dep, ∃ V' : ℝ,
    S.polynomial_measure_constant_2 * V' ≤ (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, exists_eval_growth_lipschitz⟩ := exists_bounded_vector_volume_estimate (PolynomialElimination_2.RelationTerm dep)
  set b : ℝ := ((Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℕ) : ℝ)
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.period_index_pos
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.discriminant_eq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [card_relation_terms_mul_epsilon_le S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)) ≤ volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) :=
    domain_volume_monotone le_rfl (by linarith)
  refine ⟨volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)), volume_le_card (one_le_relation_prime_pow S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (exists_eval_growth_lipschitz _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := by gcongr
  linarith

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures
