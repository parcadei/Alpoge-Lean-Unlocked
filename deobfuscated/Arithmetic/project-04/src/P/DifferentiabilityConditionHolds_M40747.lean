import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace differentiability_condition_holds_3

theorem weight_const_one_eq_exp {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (m : ℕ) (x : X) :
    U.vanishing_of_torsion_vanishing (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by
    have : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    BoundaryClosedFlags.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end differentiability_condition_holds_3

theorem differentiability_condition_holds_3 : differentiability_condition_18 := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.germ_control_of_bounded_norm n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < sq_le_sum_norm_pow_sq (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  obtain ⟨F, hF, hF0, dimension_eq, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have h_mem_664 : F ∈ U.exists_spanning_families_of_power_bound φ := by
    have hd : U.vanishing_of_torsion_vanishing (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (differentiability_condition_holds_3.weight_const_one_eq_exp U (n + 1))
    show F ∈ U.exists_polynomial_of_independent_ratios _
    rw [← hd]
    exact hF
  have h_surj_15 : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ h_surj_15 F h_mem_664
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with h_arg_10915
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have eva_108 : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have hlo_136 := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.derivation_coordinate_valuation (φ + (c' : ℝ) • U.α) := by
    rw [← hlo_136]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h_arg_10915, hF0, mul_one, hk]
    exact inv_mul_cancel₀ eva_108
  · intro x hx h_loc_7303
    simp only [Pi.smul_apply, smul_eq_mul, h_arg_10915, dimension_eq x hx h_loc_7303, mul_zero]

end w_arith.PolynomialLinearAlgebra_1.Count_1
