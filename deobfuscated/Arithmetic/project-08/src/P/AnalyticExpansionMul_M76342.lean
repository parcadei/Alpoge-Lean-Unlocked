module
public import P.ExistsGluedResidueData_M28044

@[expose] public section

noncomputable section
namespace Corollaries_1.zilber_pink_conjecture_1
open MvPowerSeries

namespace shifted_series_unit_identity

theorem mem_entire_functions_iff_analytic_on_nhd {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ exists_polynomial_of_growth ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem transform_mem_expansion_space {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ exists_polynomial_of_growth) (y : Fin 2 → ℂ) : (fun z => φ (z + y)) ∈ exists_polynomial_of_growth :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def complex_coordinate_deriv (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem analytic_partial_deriv {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (complex_coordinate_deriv i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem analytic_iterated_partial {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((complex_coordinate_deriv i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact analytic_partial_deriv ih i

theorem partial_deriv_slice {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : complex_partial_deriv i (fun ε => G (a, ε)) = fun ε => complex_coordinate_deriv i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold complex_partial_deriv complex_coordinate_deriv
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem iterate_partial_deriv_slice {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (complex_partial_deriv i)^[n] (fun ε => G (a, ε)) = fun ε => (complex_coordinate_deriv i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, partial_deriv_slice (analytic_iterated_partial hG i n), Function.iterate_succ_apply']

def mixed_coefficient (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (exists_glued_residue_data 0 fun ε => U (a, ε))

theorem analytic_coefficient_mem_growth_space {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    mixed_coefficient U μ ∈ exists_polynomial_of_growth := by
  have e : mixed_coefficient U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (complex_coordinate_deriv 0)^[μ 0] ((complex_coordinate_deriv 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (complex_partial_deriv 0)^[μ 0] ((complex_partial_deriv 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [iterate_partial_deriv_slice hU, iterate_partial_deriv_slice (analytic_iterated_partial hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (analytic_iterated_partial (analytic_iterated_partial hU 1 _) 0 _ (a, 0) trivial) hp)

def bivariate_graded_action (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : GradedPowerSeriesAction (GradedPowerSeriesAction ℂ) := fun μ => exists_glued_residue_data 0 (mixed_coefficient U μ)

theorem coeff_iterated_taylor_series (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (bivariate_graded_action U) = exists_glued_residue_data 0 (mixed_coefficient U μ) := rfl

theorem constant_coeff_eq_eval (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (exists_glued_residue_data x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (complex_partial_deriv 0)^[(0 : Fin 2 →₀ ℕ) 0] ((complex_partial_deriv 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem series_is_unit_of_nonzero_at_origin {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (h_loc_10578 : U 0 ≠ 0) : IsUnit (bivariate_graded_action U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_iterated_taylor_series, isUnit_iff_constantCoeff,
    constant_coeff_eq_eval, mixed_coefficient, coeff_zero_eq_constantCoeff_apply, constant_coeff_eq_eval]
  rw [Prod.zero_eq_mk] at h_loc_10578
  exact isUnit_iff_ne_zero.2 h_loc_10578

section Laws
variable (L : power_series_inverse_condition)
include L

theorem analytic_expansion_mul (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ exists_polynomial_of_growth) (hψ : ψ ∈ exists_polynomial_of_growth) :
    exists_glued_residue_data x (φ * ψ) = exists_glued_residue_data x φ * exists_glued_residue_data x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem glued_residue_data_sum_1 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ exists_polynomial_of_growth) : exists_glued_residue_data x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • exists_glued_residue_data x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : exists_polynomial_of_growth) : exists_polynomial_of_growth) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem glued_residue_data_sum (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ exists_polynomial_of_growth) :
    exists_glued_residue_data x (∑ i ∈ s, φ i) = ∑ i ∈ s, exists_glued_residue_data x (φ i) := by
  simpa using glued_residue_data_sum_1 L x s (fun _ => 1) hφ

theorem taylor_iterate_partial_deriv (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ exists_polynomial_of_growth) :
    (complex_partial_deriv i)^[n] φ ∈ exists_polynomial_of_growth ∧ exists_glued_residue_data x ((complex_partial_deriv i)^[n] φ) = (pderiv i)^[n] (exists_glued_residue_data x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem translated_taylor_coeff (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ exists_polynomial_of_growth) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (exists_glued_residue_data (x₀ + a) f)) ∈ exists_polynomial_of_growth ∧
      exists_glued_residue_data 0 (fun a => coeff ν (exists_glued_residue_data (x₀ + a) f)) = coeff ν (shift (exists_glued_residue_data x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := taylor_iterate_partial_deriv L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := taylor_iterate_partial_deriv L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (exists_glued_residue_data (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (complex_partial_deriv 0)^[ν 0] ((complex_partial_deriv 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (complex_partial_deriv 0)^[ν 0] ((complex_partial_deriv 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (complex_partial_deriv 0)^[ν 0] ((complex_partial_deriv 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := transform_mem_expansion_space m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := glued_residue_data_sum_1 L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem taylor_translate_zero {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ exists_polynomial_of_growth) (y : Fin 2 → ℂ) :
    exists_glued_residue_data 0 (fun z => φ (z + y)) = exists_glued_residue_data y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem analytic_factorization_series_relation {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ exists_polynomial_of_growth) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ exists_polynomial_of_growth) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    exists_glued_residue_data (x₀ + a) f * exists_glued_residue_data 0 (fun ε => U (a, ε)) = ∑ i, g i a • exists_glued_residue_data x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ exists_polynomial_of_growth := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (exists_glued_residue_data 0) (funext (hfg a))
  rw [e₁, e₂, analytic_expansion_mul L 0 (transform_mem_expansion_space hf _) m, glued_residue_data_sum_1 L 0 _ _ fun i => transform_mem_expansion_space (hh i) x,
    taylor_translate_zero L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [taylor_translate_zero L (hh i)]

end Laws

theorem analytic_property_of_series_inverse (L : power_series_inverse_condition) : theta_analytic_condition := by
  intro κ _ f U g h x₀ x hf hU h_loc_10578 hgh hfg
  refine ⟨bivariate_graded_action U, series_is_unit_of_nonzero_at_origin h_loc_10578, MvPowerSeries.ext fun μ => ?_⟩
  have com_124 := fun ν => (translated_taylor_coeff L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (exists_glued_residue_data (x₀ + a) f)) * mixed_coefficient U p.2) =
      ∑ i, coeff μ (exists_glued_residue_data x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (analytic_factorization_series_relation L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mixed_coefficient, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (exists_glued_residue_data x₀ f) * bivariate_graded_action U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, exists_glued_residue_data 0 (fun a => coeff p.1 (exists_glued_residue_data (x₀ + a) f)) * exists_glued_residue_data 0 (mixed_coefficient U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(translated_taylor_coeff L x₀ hf p.1).2, coeff_iterated_taylor_series]
    _ = exists_glued_residue_data 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (exists_glued_residue_data (x₀ + a) f)) * mixed_coefficient U p.2) := by
        rw [glued_residue_data_sum L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (exists_glued_residue_data (x₀ + a) f)) * mixed_coefficient U p.2)
          fun p => Subalgebra.mul_mem _ (com_124 p.1) (analytic_coefficient_mem_growth_space hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (analytic_expansion_mul L 0 (com_124 p.1) (analytic_coefficient_mem_growth_space hU p.2)).symm
    _ = ∑ i, coeff μ (exists_glued_residue_data x (h i)) • exists_glued_residue_data 0 (g i) := by rw [key, glued_residue_data_sum_1 L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (exists_glued_residue_data 0 (g i)) * map C (exists_glued_residue_data x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end shifted_series_unit_identity

theorem shifted_series_unit_identity_holds : shifted_series_unit_identity := shifted_series_unit_identity.analytic_property_of_series_inverse

end Corollaries_1.zilber_pink_conjecture_1
