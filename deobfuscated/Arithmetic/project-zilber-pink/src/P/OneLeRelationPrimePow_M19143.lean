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
theorem weighted_span_value_one (p : ℕ) (a : PolynomialElimination_2.Mat_100 dep) :
    PolynomialElimination_2.weighted_span_value p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [PolynomialElimination_2.weighted_span_value, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem mem_homogeneous_system_iff {p : ℕ} {N : ℝ} {a : PolynomialElimination_2.Mat_100 dep} :
    a ∈ homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      PolynomialElimination_2.weighted_span_value p 1 a < N := by
  simp only [homogeneous_system_of_integral_extension, EquivariantDomainMap, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, weighted_span_value_one]
  exact and_iff_right fun β => by positivity

theorem equivariant_map_of_integral_condition {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    EquivariantDomainMap (0 : B → ℝ) c N = bounded_real_vectors B N := by
  ext x
  simp [EquivariantDomainMap, bounded_real_vectors, hc]

variable (S : LocalMatrixApproximation dep)

theorem one_le_relation_prime_pow (β : PolynomialElimination_2.RelationTerm dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem epsilon_le_one : S.P.ε ≤ 1 := by
  nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep))]

theorem card_relation_terms_mul_epsilon_le : Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]

theorem rank_mul_box_volume_le : S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.volume_error_bound).1, mul_le_mul_of_nonneg_right (card_relation_terms_mul_epsilon_le S) h0]

theorem exists_volume_card_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : LocalMatrixApproximation dep,
    S.polynomial_measure_constant_2 * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤
        (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.polynomial_measure_constant_2 * ((1 + C * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := exists_bounded_vector_volume_estimate (PolynomialElimination_2.RelationTerm dep)
  refine ⟨C * Fintype.card (PolynomialElimination_2.RelationTerm dep), by positivity, fun S =>
    ⟨volume_le_card (one_le_relation_prime_pow S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := weighted_volume_bound (τ := 0) (one_le_relation_prime_pow S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [equivariant_map_of_integral_condition (c := 0 + (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) / S.P.N ≤
      Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by
    rw [div_le_iff₀ S.period_index_pos, mul_assoc, ← S.ok.discriminant_eq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.eight_le_delta])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.period_index_pos (Nat.cast_nonneg _)
    ((div_le_one S.period_index_pos).mp (hx.trans ((card_relation_terms_mul_epsilon_le S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.measure_parameter_pos.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem exists_auxiliary_volume_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : LocalMatrixApproximation dep, ∃ V' : ℝ,
    S.polynomial_measure_constant_2 * V' ≤ (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := exists_bounded_vector_volume_estimate (PolynomialElimination_2.RelationTerm dep)
  refine ⟨8 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * S.P.N := by rw [S.ok.discriminant_eq]; ring
  generalize 4 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.period_index_pos
  have hu : 0 ≤ (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := card_relation_terms_mul_epsilon_le S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (bounded_real_vectors _ (S.P.N - s)), volume_le_card (one_le_relation_prime_pow S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, domain_volume_monotone le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s)) ≤
      volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) :=
    domain_volume_monotone le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures
