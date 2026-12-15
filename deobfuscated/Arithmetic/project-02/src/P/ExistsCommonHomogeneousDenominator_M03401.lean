import P.Cone_M84509

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace MeasureIntegration
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem differentiable_linear_coordinate {k : ℕ} (hW : ∀ i, U.is_differentiable_function (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.is_differentiable_function fun x => A (fun i => W i x) j := by
  classical
  refine differentiable_congr_on (differentiable_function_sum (s := Finset.univ) fun i _ =>
    admissible_mul_discriminant (hW i) (boundary_condition_const (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem exists_common_homogeneous_denominator (sh : extend_family_off_zero_locus) (al : Algebraic_1) (hU : U.radial_contraction_and_connected) (hW : ∀ i, U.is_differentiable_function (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := vanishing_product_dichotomy_1 (Z := con_100 U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (cone_vanishing_product_dichotomy sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((matrix_tail_relation W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : analytic_coordinate_family_condition_on (con_100 U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (differentiable_linear_coordinate hW _ 0)).1 _ (fun j => differentiable_linear_coordinate hW _ j.succ)
      ((matrix_tail_relation W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (matrix_tail_relation W A).1 hA, fun x hx => norm_le_mul_of_unit_bound hC hx⟩

private theorem quadratic_coordinate_factorization {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + exists_bounded_radical_certificate t) = exists_bounded_radical_certificate y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [exists_bounded_radical_certificate, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem sum_sq_le_card_mul_norm_bound {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    exists_bounded_radical_certificate v ≤ Fintype.card ι * C ^ 2 * exists_bounded_radical_certificate w :=
  calc exists_bounded_radical_certificate v ≤ Fintype.card ι * ‖v‖ ^ 2 := quadratic_sum_le_card_mul_norm_sq v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * exists_bounded_radical_certificate w := by gcongr; exact norm_sq_le_coordinate_bound w

end MeasureIntegration

theorem analytic_measure_condition_10 : analytic_differentiability_condition_30 := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := MeasureIntegration.exists_common_homogeneous_denominator sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (boundary_condition_const 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => MeasureIntegration.differentiable_linear_coordinate hW A j.succ) (MeasureIntegration.differentiable_linear_coordinate hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    MeasureIntegration.differentiable_linear_coordinate hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [MeasureIntegration.quadratic_coordinate_factorization h₀ hp]
  have h₁ := MeasureIntegration.sum_sq_le_card_mul_norm_bound (hC x (domain_subset_of_unit_multiplier hV hx))
  have h₂ := MeasureIntegration.sum_sq_le_card_mul_norm_bound (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hyperbolic_bound_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hyperbolic_bound_nonneg _)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
