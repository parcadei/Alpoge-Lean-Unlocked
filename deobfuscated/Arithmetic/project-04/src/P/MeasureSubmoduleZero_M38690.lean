import P.TangentMinorCrossIdentity_M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace SubmoduleMeasure_1

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

private def boundary_function_condition (U : BoundaryClosedFlags X n) (a : ℕ) (φ : X → ℝ) : Prop := ∃ c > (0 : ℝ), ∃ M : ℝ,
  ∀ ξ r σ, U.evaluation_chart_condition (ball ξ r) σ → r ≤ c * tangent_minor_cross_identity U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M

private theorem boundary_function_condition.mono {a b : ℕ} {φ : X → ℝ} (h : boundary_function_condition U a φ) (hab : a ≤ b) : boundary_function_condition U b φ := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨K, hK, hle⟩ := exists_minor_pow_bound U.Δ hab
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨c / K, by positivity, M, fun ξ r σ hσ hr => h ξ r σ hσ (hr.trans ?_)⟩
  calc c / K * tangent_minor_cross_identity U.Δ ξ ^ b ≤ c / K * (K * tangent_minor_cross_identity U.Δ ξ ^ a) := by
        gcongr
        exact hle ξ
    _ = _ := by field_simp

private theorem measure_submodule_zero (a : ℕ) : boundary_function_condition U a 0 := ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ => by simp⟩

private theorem boundary_function_condition.add {a : ℕ} {φ ψ : X → ℝ} (h : boundary_function_condition U a φ) (h' : boundary_function_condition U a ψ) :
    boundary_function_condition U a (φ + ψ) := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨c', hc', M', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', M + M', fun ξ r σ hσ hr ζ hζ => ?_⟩
  have h0 : 0 ≤ tangent_minor_cross_identity U.Δ ξ ^ a := pow_nonneg (shifted_ratio_nonneg _ _) _
  have h1 := h ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)) ζ hζ
  have h2 := h' ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)) ζ hζ
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem boundary_function_condition.smul {a : ℕ} {φ : X → ℝ} (h : boundary_function_condition U a φ) (t : ℝ) : boundary_function_condition U a (t • φ) := by
  obtain ⟨c, hc, M, h⟩ := h
  refine ⟨c, hc, |t| * M, fun ξ r σ hσ hr ζ hζ => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h ξ r σ hσ hr ζ hζ) (abs_nonneg t)

theorem exists_uniform_cusp_exponent (h_loc_1047 : small_chart_oscillation_le_one) (hU : U.radial_contraction_condition) {ι : Type} [Finite ι] {B : ι → X → ℝ}
    (hB : ∀ i, U.IsMeromorphicUnitAtCusp (B i)) : ∃ a : ℕ, 1 ≤ a ∧ ∀ φ ∈ Submodule.span ℝ (range B), ∃ c > (0 : ℝ), ∃ M : ℝ,
      ∀ ξ r σ, U.evaluation_chart_condition (ball ξ r) σ → r ≤ c * tangent_minor_cross_identity U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M := by
  have h1 : ∀ i, ∃ a, boundary_function_condition U a (B i) := fun i => by
    refine Submodule.span_induction (p := fun φ _ => ∃ a, boundary_function_condition U a φ) ?_ ⟨0, measure_submodule_zero 0⟩ ?_ ?_ (hB i)
    · intro φ hφ
      obtain ⟨a, c, hc, h⟩ := h_loc_1047 n X U φ hU hφ
      exact ⟨a, c, hc, 1, h⟩
    · rintro φ ψ - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨max a b, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
    · rintro t φ - ⟨a, ha⟩
      exact ⟨a, ha.smul t⟩
  choose a ha using h1
  obtain ⟨b, hb⟩ := Finite.bddAbove_range a
  refine ⟨b + 1, Nat.le_add_left _ _, fun φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun φ _ => boundary_function_condition U (b + 1) φ) ?_ (measure_submodule_zero _)
    (fun _ _ _ _ => boundary_function_condition.add) (fun t _ _ h => h.smul t) hφ
  rintro _ ⟨i, rfl⟩
  exact (ha i).mono ((hb (mem_range_self i)).trans (Nat.le_succ _))

end SubmoduleMeasure_1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
