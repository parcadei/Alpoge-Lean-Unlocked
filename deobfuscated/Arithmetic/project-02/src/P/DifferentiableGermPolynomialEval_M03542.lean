import P.ExistsPeriodFunctionFamily_M60859
import P.LaurentExtensionOfIntegrallyClosed_M09079

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def meromorphic_function_subalgebra (l : meromorphic_differential_condition) {U : BoundaryClosedFlags Y n} (hU : U.radial_contraction_condition) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.is_differentiable_function f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem differentiable_germ_polynomial_eval {T : BoundaryClosedFlags Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.DifferentiablePointGerm fun z => f (q z)) (ht : T.DifferentiablePointGerm t) (Q : S[X]) :
    T.DifferentiablePointGerm fun z => Q.eval₂ (eval_nested_mv_polynomial S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem analytic_differentiability_criterion_2 : generator_analytic_germ_condition := by
  intro l e exists_valuation_comparison_family du exists_uniform_valuation_bound_of_is_algebraic fb derivation_residue_set g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := exists_period_function_family e exists_valuation_comparison_family du hg (meromorphic_function_subalgebra l.germ_control_of_bounded_norm hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D mat_106 ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (eval_nested_mv_polynomial _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, eva_108, h_mem_2487⟩ := derivation_residue_set _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ eva_108 z hz)
  have ht : T.DifferentiablePointGerm fun z => z.2.1 := by simpa [hp] using ((l.germ_control_of_bounded_norm 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := differentiable_germ_polynomial_eval (S := meromorphic_function_subalgebra l.germ_control_of_bounded_norm hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (eval_nested_mv_polynomial _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (eval_nested_mv_polynomial _ z.1) z.2.1
  have hh : ∀ i, T.DifferentiablePointGerm (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((exists_uniform_valuation_bound_of_is_algebraic 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := laurent_extension_of_integrally_closed e.finite_coordinate_condition_8 e.period_generator_1 (e.field_differential_condition.1 g _ (hC x).1) hk (mat_106 x).1
    (mat_106 x).2.1 (hC x).2.2.2 hx (mat_106 x).2.2.1 hp h_mem_2487 fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (mat_106 x).1 (mat_106 x).2.1 (ha x) hM hF hbij
    ((l.germ_control_of_bounded_norm 1 _ _ hF).2.2.1 _ _ (hT.differentiable_on_fiber l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.differentiable_germ_on_fiber l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (fiber_flags U T Prod.fst z.1).p z 0 = z.2.1 := by simp [fiber_flags, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
