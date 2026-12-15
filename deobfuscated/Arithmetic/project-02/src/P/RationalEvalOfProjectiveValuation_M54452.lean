import P.ExistsValuationAdaptedCoordinates_M25782
import P.ContinuousMeasureComparison_M87811
import P.AnalyticDifferentiabilityLaw_M43276

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
open GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {B : Type} [TopologicalSpace B] {U : BoundaryClosedFlags B 1} {m : ℕ} {E : Fin (m + 1) → B → ℂ}

omit [TopologicalSpace B] in
private theorem norm_discriminant_mul_sum_bound {a e : ℕ} {C : ℝ} (hC : 0 < C) {ξ : Space_1 2} {x : B} (hx : U.p x = exists_valuation_adapted_coordinates ξ)
    (h : ∀ i, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖E i x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ e) :
    ‖MvPolynomial.eval (exists_valuation_adapted_coordinates ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ)‖ ≤ (m + 1) * C * (1 + exists_bounded_radical_certificate ξ) ^ (e + m) := by
  have h0 := one_le_one_add_radical_bound ξ
  have h1 : ‖ξ 1‖ ≤ 1 + exists_bounded_radical_certificate ξ := by nlinarith [norm_sq_le_energy ξ 1, sq_nonneg (‖ξ 1‖ - 1)]
  have h2 := radical_bound_adapted_le ξ
  have h3 := hyperbolic_bound_nonneg (exists_valuation_adapted_coordinates ξ)
  rw [hx] at h
  rw [Finset.mul_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => C * (1 + exists_bounded_radical_certificate ξ) ^ (e + m)) fun i _ => ?_).trans_eq (by simp [mul_assoc])
  rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, ← mul_assoc]
  refine mul_le_mul ((h i).trans (by gcongr)) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (pow_le_pow_right₀ h0 (Nat.le_of_lt_succ i.2))

theorem exists_projective_relation (l : EquivariantRadialContraction) (hU : U.radial_contraction_condition) (hE : ∀ i, U.is_differentiable_function (E i)) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ ξ : Space_1 2, MvPolynomial.eval (exists_valuation_adapted_coordinates ξ) U.Δ ≠ 0 →
      (MvPolynomial.eval ξ Q ≠ 0 ↔ ∀ x ∈ U.exists_nearby_value_with_bounded_finset (exists_valuation_adapted_coordinates ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0) := by
  obtain ⟨a, C, hC, hb⟩ := coordinate_weighted_bound hE
  have hbase : Differentiable ℂ exists_valuation_adapted_coordinates := fun ξ => (analytic_at_adapted_coordinates ξ).differentiableAt
  obtain ⟨Q, -, hQ⟩ := continuous_measure_comparison_1 l.bound_index (analytic_differentiability_law l.bound_index l.differentiability_condition_13) l.differentiability_condition_13 2
    ((a * (U.Δ.totalDegree + 1) + m) * 2 * U.finrank_adjoin_le_card_of_galois_labels) (MvPolynomial.rename (fun _ => 0) U.Δ)
    (fun ξ => ∏ᶠ x ∈ U.exists_nearby_value_with_bounded_finset (exists_valuation_adapted_coordinates ξ), MvPolynomial.eval (exists_valuation_adapted_coordinates ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ))
    ((((m + 1) * C) ^ 2) ^ U.finrank_adjoin_le_card_of_galois_labels)
    (fun h => hU.1 (MvPolynomial.rename_injective _ (fun _ _ _ => Subsingleton.elim _ _) (h.trans (map_zero _).symm)))
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_local_evaluation_charts l.analytic_family_specialization_1 hU ((eval_rename_first ξ _).symm.trans_ne hξ)
      have : DifferentiableAt ℂ
          (fun ζ => ∏ j, MvPolynomial.eval (exists_valuation_adapted_coordinates ζ) U.Δ ^ a * ∑ i, E i (σ j (exists_valuation_adapted_coordinates ζ)) * ζ 1 ^ (i : ℕ)) ξ := by
        refine (HasFDerivAt.finsetProd fun j _ => DifferentiableAt.hasFDerivAt ?_).differentiableAt
        refine ((((differentiable_mv_polynomial_eval U.Δ).comp hbase) ξ).pow a).mul (DifferentiableAt.fun_sum fun i _ => ?_)
        exact ((((hE i).1 _ _ (h1 j)).differentiableAt (ball_mem_nhds _ hr)).comp ξ (hbase ξ)).mul
          ((differentiableAt_apply (𝕜 := ℂ) 1 ξ).pow _)
      refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [continuous_adapted_coordinates.continuousAt.eventually (ball_mem_nhds _ hr)] with ζ hζ
        using finprod_eq_prod_of_bij_on (h2 _ hζ) _)
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_local_evaluation_charts l.analytic_family_specialization_1 hU (eval_rename_first ξ _ ▸ hξ)
      have hm := mem_ball_self (x := exists_valuation_adapted_coordinates ξ) hr
      have h0 := one_add_radical_bound_pos ξ
      rw [finprod_eq_prod_of_bij_on (h2 _ hm), norm_prod, ← Finset.prod_pow, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_discriminant_mul_sum_bound hC ((h1 j).2.2 _ hm).2 fun i => hb i _ ((h1 j).2.2 _ hm).1) 2).trans_eq (by simp))
  refine ⟨Q, fun ξ hξ => ?_⟩
  obtain ⟨r, hr, σ, -, -, h2⟩ := exists_local_evaluation_charts l.analytic_family_specialization_1 hU hξ
  have hσ := h2 _ (mem_ball_self hr)
  rw [← hQ ξ (by rwa [eval_rename_first]), finprod_eq_prod_of_bij_on hσ, Finset.prod_ne_zero_iff, ← hσ.image_eq]
  simp only [Finset.mem_univ, image_univ, forall_mem_range, mul_ne_zero_iff, pow_ne_zero a hξ, ne_eq, forall_const,
    not_false_eq_true, true_and]

theorem exists_parameter_avoiding_common_zeros (hU : U.radial_contraction_condition) (hE : ∀ x ∈ U.Ω, ∃ i, E i x ≠ 0) (v : Space_1 1) :
    ∃ t : ℂ, ∀ x ∈ U.exists_nearby_value_with_bounded_finset v, ∑ i, E i x * t ^ (i : ℕ) ≠ 0 := by
  have hfin : (⋃ x ∈ U.exists_nearby_value_with_bounded_finset v, {t : ℂ | ∑ i, E i x * t ^ (i : ℕ) = 0}).Finite := by
    refine (hU.2.2.2 v).biUnion fun x hx => ?_
    obtain ⟨j, hj⟩ := hE x hx.1
    have eva_108 : (∑ i, C (E i x) * X ^ (i : ℕ) : ℂ[X]) ≠ 0 := fun h => hj (by
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using congrArg (coeff · j) h)
    refine (finite_setOfPred_isRoot eva_108).subset fun t ht => ?_
    simpa [eval_finsetSum] using ht
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  exact ⟨t, fun x hx h => ht (mem_iUnion₂.2 ⟨x, hx, h⟩)⟩

theorem rational_eval_of_projective_valuation {Δ : MvPolynomial (Fin 2) ℂ} {a t : ℂ} (h : MvPolynomial.eval ![a, t] Δ ≠ 0) :
    MvPolynomial.aeval ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)] Δ ≠ 0 := fun h0 => h (by
  have := MvPolynomial.comp_aeval_apply ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)]
    (MvPolynomial.aeval fun _ => t) Δ
  rw [h0, map_zero, MvPolynomial.aeval_eq_eval] at this
  refine Eq.trans (congrArg (MvPolynomial.eval · Δ) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) this.symm <;> simp)

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
