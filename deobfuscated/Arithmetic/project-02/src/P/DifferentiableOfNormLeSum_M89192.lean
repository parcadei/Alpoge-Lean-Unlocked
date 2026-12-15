import P.ExistsValuationAdaptedCoordinates_M25782
import P.RootNormLeCoefficientSum_M99463

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
open GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem differentiable_of_norm_le_sum {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : BoundaryClosedFlags X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.DifferentiablePointGerm f) (hF : ∀ i, V.is_differentiable_function (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.is_differentiable_function f := by
  obtain ⟨a, C, -, hb⟩ := coordinate_weighted_bound hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : BoundaryClosedFlags B 1} {u : B → GaloisEquivariantPlaneData k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem differentiable_pullback_boundary_projection {f : B → ℂ} (hf : U.is_differentiable_function f)
    (h : (plane_boundary_flags U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).DifferentiablePointGerm fun z => f z.1) :
    (plane_boundary_flags U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).is_differentiable_function fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (radical_growth_bound hf).exists
  obtain ⟨K, hK, hQ⟩ := GeneratedSubspace.exists_polynomial_norm_bound Q
  refine differentiable_of_polynomial_growth h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := radical_bound_adapted_le ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := hyperbolic_bound_nonneg (U.p z.1)
  rw [project_first_pair] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + exists_bounded_radical_certificate ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, eval_rename_first, project_first_pair, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem differentiable_boundary_coordinate {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (plane_boundary_flags U u Δ).DifferentiablePointGerm fun z => z.2.2)
    (hu : ∀ p, (plane_boundary_flags U u Δ).is_differentiable_function fun z => (u z.1).1 p) : (plane_boundary_flags U u Δ).is_differentiable_function fun z => z.2.2 := by
  have hT : (plane_boundary_flags U u Δ).is_differentiable_function fun z => z.2.1 :=
    differentiable_congr_on (differentiable_polynomial_eval_2 (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine differentiable_of_norm_le_sum (ι := Option (Option (PairedCoordinateIndices k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [boundary_condition_const 1, differentiable_function_pow hT _, admissible_mul_discriminant (hu p) (differentiable_function_pow hT _)]
  · simpa [Fintype.sum_option] using ArithmeticProducts.root_norm_le_coefficient_sum hk hz.2.2

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
