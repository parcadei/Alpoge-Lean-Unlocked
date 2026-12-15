module
public import P.PartialDerivMemGrowthSpace_M11274
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace Corollaries_1.zilber_pink_conjecture_1
open MvPowerSeries _root_.Corollaries_1.zilber_pink_conjecture_1.AnalyticDifferentiability

namespace power_series_inverse_condition

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem mixed_partial_coefficient_fin_two (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (exists_glued_residue_data x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (complex_partial_deriv 0)^[μ 0] ((complex_partial_deriv 1)^[μ 1] f) x := rfl

theorem constant_coeff_eq_eval (x : Fin 2 → ℂ) : constantCoeff (exists_glued_residue_data x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, mixed_partial_coefficient_fin_two]

theorem elimination_data_compatible (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) (x : Fin 2 → ℂ) : exists_glued_residue_data x (f + g) = exists_glued_residue_data x f + exists_glued_residue_data x g := by
  ext μ
  rw [map_add, mixed_partial_coefficient_fin_two, mixed_partial_coefficient_fin_two, mixed_partial_coefficient_fin_two, iterated_derivation_product_formula hf hg, iterated_derivation_product_formula (iterate_derivation_mem_1 hf 1 _) (iterate_derivation_mem_1 hg 1 _)]
  simp [mul_add]

theorem iterated_action_smul (hf : f ∈ exists_polynomial_of_growth) (c : ℂ) (x : Fin 2 → ℂ) : exists_glued_residue_data x (c • f) = c • exists_glued_residue_data x f := by
  ext μ
  rw [map_smul, mixed_partial_coefficient_fin_two, mixed_partial_coefficient_fin_two, iterate_partial_deriv_smul hf, iterate_partial_deriv_smul (iterate_derivation_mem_1 hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem residue_data_partial_deriv (hf : f ∈ exists_polynomial_of_growth) (x : Fin 2 → ℂ) (i : Fin 2) :
    exists_glued_residue_data x (complex_partial_deriv i f) = pderiv i (exists_glued_residue_data x f) := by
  ext μ
  rw [coeff_pderiv, mixed_partial_coefficient_fin_two, mixed_partial_coefficient_fin_two]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, iterate_partial_deriv_comm hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (complex_partial_deriv 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem bivariate_multiindex_induction {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem coeff_succ_eq_inv_mul_pderiv_coeff (F : GradedPowerSeriesAction ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem complex_partial_deriv_zero (i : Fin 2) : complex_partial_deriv i 0 = 0 := complex_partial_deriv_const 0 i

theorem analytic_fixed_point_condition (x : Fin 2 → ℂ) : exists_glued_residue_data x 0 = 0 := by
  ext μ
  rw [mixed_partial_coefficient_fin_two, Function.iterate_fixed (complex_partial_deriv_zero 1), Function.iterate_fixed (complex_partial_deriv_zero 0)]
  simp

theorem matrix_coordinate_fiber_eq (x : Fin 2 → ℂ) : exists_glued_residue_data x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← residue_data_partial_deriv (one_mem exists_polynomial_of_growth), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, complex_partial_deriv_const,
      analytic_fixed_point_condition, pderiv_one]
  · rw [constant_coeff_eq_eval, map_one]
    rfl

theorem analytic_expansion_mul (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) (x : Fin 2 → ℂ) : exists_glued_residue_data x (f * g) = exists_glued_residue_data x f * exists_glued_residue_data x g := by
  suffices h : ∀ μ f g, f ∈ exists_polynomial_of_growth → g ∈ exists_polynomial_of_growth → coeff μ (exists_glued_residue_data x (f * g)) = coeff μ (exists_glued_residue_data x f * exists_glued_residue_data x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine bivariate_multiindex_induction (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, constant_coeff_eq_eval,
      constant_coeff_eq_eval, constant_coeff_eq_eval]
    rfl
  · rw [coeff_succ_eq_inv_mul_pderiv_coeff, coeff_succ_eq_inv_mul_pderiv_coeff, ← residue_data_partial_deriv (mul_mem hf hg), complex_partial_deriv_mul hf hg,
      elimination_data_compatible (mul_mem (partial_deriv_mem_growth_space hf i) hg) (mul_mem hf (partial_deriv_mem_growth_space hg i)), map_add,
      ih _ _ (partial_deriv_mem_growth_space hf i) hg, ih _ _ hf (partial_deriv_mem_growth_space hg i), Derivation.leibniz, ← residue_data_partial_deriv hf,
      ← residue_data_partial_deriv hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (exists_glued_residue_data x f * _)), mul_comm (exists_glued_residue_data x g)]

def hom_of_frobenius_derivation (x : Fin 2 → ℂ) : exists_polynomial_of_growth →ₐ[ℂ] GradedPowerSeriesAction ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => exists_glued_residue_data x f
      map_add' := fun f g => elimination_data_compatible f.2 g.2 x
      map_smul' := fun c f => iterated_action_smul f.2 c x }
    (matrix_coordinate_fiber_eq x) fun f g => analytic_expansion_mul f.2 g.2 x

theorem taylor_data_translate (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : exists_glued_residue_data x (fun z => f (z + y)) = exists_glued_residue_data (x + y) f := by
  ext μ
  rw [mixed_partial_coefficient_fin_two, mixed_partial_coefficient_fin_two, iterate_partial_deriv_translate, iterate_partial_deriv_translate]

theorem eventually_deriv_ray (hf : f ∈ exists_polynomial_of_growth) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((differentiable_polynomial_along_line hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem fderiv_eq_sum_partials (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • complex_partial_deriv 0 f + v 1 • complex_partial_deriv 1 f := funext fun z => by
  have wed_100 : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [wed_100]
  simp [complex_partial_deriv]

theorem taylor_data_directional_derivative (hf : f ∈ exists_polynomial_of_growth) (x v : Fin 2 → ℂ) :
    exists_glued_residue_data x (fun z => fderiv ℂ f z v) = map_of_equiv_add_smul v (exists_glued_residue_data x f) := by
  rw [fderiv_eq_sum_partials, elimination_data_compatible (exists_polynomial_of_growth.smul_mem (partial_deriv_mem_growth_space hf 0) _) (exists_polynomial_of_growth.smul_mem (partial_deriv_mem_growth_space hf 1) _),
    iterated_action_smul (partial_deriv_mem_growth_space hf 0), iterated_action_smul (partial_deriv_mem_growth_space hf 1), residue_data_partial_deriv hf, residue_data_partial_deriv hf, map_of_equiv_add_smul,
    Fin.sum_univ_two]

theorem iterated_directional_deriv_mem (hf : f ∈ exists_polynomial_of_growth) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ exists_polynomial_of_growth := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (directional_derivative_mem_growth_space hf v)

theorem taylor_data_iterated_derivative (hf : f ∈ exists_polynomial_of_growth) (x v : Fin 2 → ℂ) (k : ℕ) :
    (map_of_equiv_add_smul v)^[k] (exists_glued_residue_data x f) = exists_glued_residue_data x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← taylor_data_directional_derivative hf, ih (directional_derivative_mem_growth_space hf v),
      Function.iterate_succ_apply]

theorem iterated_period_derivation_translate (hf : f ∈ exists_polynomial_of_growth) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', eventually_deriv_ray hf, ih (directional_derivative_mem_growth_space hf v), Function.iterate_succ_apply]

theorem iterated_directional_deriv_eq_constant_coeff (hf : f ∈ exists_polynomial_of_growth) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((map_of_equiv_add_smul v)^[k] (exists_glued_residue_data x f)) := by
  rw [iterated_period_derivation_translate hf, taylor_data_iterated_derivative hf, constant_coeff_eq_eval]
  simp only [zero_smul, add_zero]

theorem zero_of_taylor_data_zero (hf : f ∈ exists_polynomial_of_growth) (x : Fin 2 → ℂ) (h : exists_glued_residue_data x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [iterated_directional_deriv_eq_constant_coeff hf, h, Function.iterate_fixed (by simp [map_of_equiv_add_smul]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (differentiable_polynomial_along_line hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end power_series_inverse_condition

open power_series_inverse_condition in
theorem power_series_inverse : power_series_inverse_condition := fun x =>
  ⟨⟨hom_of_frobenius_derivation x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (zero_of_taylor_data_zero f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨partial_deriv_mem_growth_space hf i, residue_data_partial_deriv hf x i⟩, taylor_data_translate _ x,
      iterated_directional_deriv_eq_constant_coeff hf x⟩⟩

end Corollaries_1.zilber_pink_conjecture_1
