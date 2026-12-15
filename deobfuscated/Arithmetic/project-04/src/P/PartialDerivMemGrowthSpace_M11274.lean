module
public import P.ExistsGluedResidueData_M28044
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace Corollaries_1.zilber_pink_conjecture_1
open MvPowerSeries
open scoped ContDiff

namespace AnalyticDifferentiability

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem differentiable_polynomial_along_line (hf : f ∈ exists_polynomial_of_growth) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem directional_derivative_mem_growth_space (hf : f ∈ exists_polynomial_of_growth) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ exists_polynomial_of_growth := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem partial_deriv_mem_growth_space (hf : f ∈ exists_polynomial_of_growth) (i : Fin 2) : complex_partial_deriv i f ∈ exists_polynomial_of_growth := directional_derivative_mem_growth_space hf _

theorem iterate_derivation_mem_1 (hf : f ∈ exists_polynomial_of_growth) (i : Fin 2) (n : ℕ) : (complex_partial_deriv i)^[n] f ∈ exists_polynomial_of_growth := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (partial_deriv_mem_growth_space hf i)

theorem complex_partial_deriv_add_1 (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) (i : Fin 2) :
    complex_partial_deriv i (f + g) = complex_partial_deriv i f + complex_partial_deriv i g := funext fun z => by
  simp [complex_partial_deriv, fderiv_add (differentiable_polynomial_along_line hf z) (differentiable_polynomial_along_line hg z)]

theorem complex_partial_deriv_smul_1 (hf : f ∈ exists_polynomial_of_growth) (c : ℂ) (i : Fin 2) : complex_partial_deriv i (c • f) = c • complex_partial_deriv i f :=
  funext fun z => by simp [complex_partial_deriv, fderiv_const_smul (differentiable_polynomial_along_line hf z)]

theorem complex_partial_deriv_mul (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) (i : Fin 2) :
    complex_partial_deriv i (f * g) = complex_partial_deriv i f * g + f * complex_partial_deriv i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (differentiable_polynomial_along_line hf z) (differentiable_polynomial_along_line hg z)]
  simp [complex_partial_deriv]
  ring

theorem complex_partial_deriv_const (c : ℂ) (i : Fin 2) : complex_partial_deriv i (fun _ => c) = 0 := funext fun z => by
  simp [complex_partial_deriv]

theorem complex_partial_deriv_comm (hf : f ∈ exists_polynomial_of_growth) : complex_partial_deriv 0 (complex_partial_deriv 1 f) = complex_partial_deriv 1 (complex_partial_deriv 0 f) := by
  have second : ∀ (z : Fin 2 → ℂ) (e e' : Fin 2 → ℂ), fderiv ℂ (fun w => fderiv ℂ f w e) z e' = fderiv ℂ (fderiv ℂ f) z e' e :=
    fun z e e' => by
      rw [fderiv_clm_apply ((AnalyticOnNhd.fderiv hf z (Set.mem_univ _)).differentiableAt)
        (differentiableAt_const e)]
      simp
  funext z
  change fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 1 1)) z (Pi.single 0 1) =
    fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 0 1)) z (Pi.single 1 1)
  rw [second, second]
  exact ((hf z (Set.mem_univ _)).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega _ _

theorem iterate_partial_deriv_comm (hf : f ∈ exists_polynomial_of_growth) (n : ℕ) :
    (complex_partial_deriv 1)^[n] (complex_partial_deriv 0 f) = complex_partial_deriv 0 ((complex_partial_deriv 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← complex_partial_deriv_comm hf, ih (partial_deriv_mem_growth_space hf 1),
      Function.iterate_succ_apply]

theorem iterated_derivation_product_formula (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) (i : Fin 2) (n : ℕ) :
    (complex_partial_deriv i)^[n] (f + g) = (complex_partial_deriv i)^[n] f + (complex_partial_deriv i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, complex_partial_deriv_add_1 hf hg,
      ih (partial_deriv_mem_growth_space hf i) (partial_deriv_mem_growth_space hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem iterate_partial_deriv_smul (hf : f ∈ exists_polynomial_of_growth) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (complex_partial_deriv i)^[n] (c • f) = c • (complex_partial_deriv i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, complex_partial_deriv_smul_1 hf, ih (partial_deriv_mem_growth_space hf i),
      Function.iterate_succ_apply]

theorem iterate_partial_deriv_translate (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (complex_partial_deriv i)^[n] (fun z => f (z + y)) = fun z => (complex_partial_deriv i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [complex_partial_deriv, fderiv_comp_add_right]

end AnalyticDifferentiability

end Corollaries_1.zilber_pink_conjecture_1
