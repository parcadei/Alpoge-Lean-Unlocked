module
public import P.ExistsConstantApproximation_M53508
public import P.ResidueChangeOfVariable_M36473

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (k) in
def valuation_scalar_value (x : F) (α : PadicComplexValuation k F → F) : k := ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (α P)

theorem valuation_image_mul_mem {α β : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) (hβ : β ∈ valuation_algebra_map k F) : α * β ∈ valuation_algebra_map k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem pow_mem_valuation_algebra {α : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) (n : ℕ) : α ^ n ∈ valuation_algebra_map k F := by
  induction n with
  | zero => rw [pow_zero]; exact constant_mem_valuation_algebra 1
  | succ n ih => simpa [pow_succ] using valuation_image_mul_mem ih hα

theorem smul_mem_valuation_algebra {α : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) (c : k) : c • α ∈ valuation_algebra_map k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (period_map_absolute_value_bound D).smul_mem c hD⟩

theorem mem_valuation_algebra_of_finite_exceptions {α : PadicComplexValuation k F → F} (h : {P : PadicComplexValuation k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ valuation_algebra_map k F := by
  classical
  refine ⟨Finsupp.onFinset h.toFinset
    (fun P => if P ∈ h.toFinset then WithZero.log (P.1 (α P)) else 0)
    (fun P hP => by by_contra hc; exact hP (ite_eq_right hc)), fun P => ?_⟩
  rw [Finsupp.onFinset_apply]
  split_ifs with hP
  · have hS : ¬ P.1 (α P) ≤ 1 := by simpa using hP
    have h0 : P.1 (α P) ≠ 0 := fun e => hS (e ▸ zero_le)
    rw [WithZero.exp_log h0]
  · have hS : P.1 (α P) ≤ 1 := by simpa using hP
    simpa using hS

variable {x : F} (hx : valuation_tuple_condition k x)
include hx

private theorem exists_prescribed_valuation_values : ∃ ω : (PadicComplexValuation k F → F) →ₗ[k] k, DerivationAnnihilator ω (relative_derivation_at k x) ∧
    ∀ α ∈ valuation_algebra_map k F, valuation_scalar_value k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := functional_eq_finsum_residues hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem valuation_scalar_add {α β : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) (hβ : β ∈ valuation_algebra_map k F) :
    valuation_scalar_value k x (α + β) = valuation_scalar_value k x α + valuation_scalar_value k x β := by
  obtain ⟨ω, -, hω⟩ := exists_prescribed_valuation_values hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem valuation_scalar_smul {α : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) (c : k) :
    valuation_scalar_value k x (c • α) = c * valuation_scalar_value k x α := by
  obtain ⟨ω, -, hω⟩ := exists_prescribed_valuation_values hx
  rw [hω _ (smul_mem_valuation_algebra hα c), hω _ hα, map_smul, smul_eq_mul]

theorem valuation_scalar_value_sub {α β : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) (hβ : β ∈ valuation_algebra_map k F) :
    valuation_scalar_value k x (α - β) = valuation_scalar_value k x α - valuation_scalar_value k x β := by
  obtain ⟨ω, -, hω⟩ := exists_prescribed_valuation_values hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem valuation_scalar_value_sum {ι : Type} (s : Finset ι) {α : ι → PadicComplexValuation k F → F} (hα : ∀ i ∈ s, α i ∈ valuation_algebra_map k F) :
    valuation_scalar_value k x (∑ i ∈ s, α i) = ∑ i ∈ s, valuation_scalar_value k x (α i) := by
  obtain ⟨ω, -, hω⟩ := exists_prescribed_valuation_values hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem valuation_scalar_const (f : F) : valuation_scalar_value k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := exists_prescribed_valuation_values hx
  rw [hω _ (constant_mem_valuation_algebra f), hW.const]

theorem valuation_scalar_value_eq_zero {α : PadicComplexValuation k F → F} (hα : α ∈ period_map_absolute_value_bound (relative_derivation_at k x)) :
    valuation_scalar_value k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := exists_prescribed_valuation_values hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem valuation_scalar_change_parameter {t : F} (ht : valuation_tuple_condition k t) (α : PadicComplexValuation k F → F) :
    valuation_scalar_value k t α = valuation_scalar_value k x (rat_func_derivation k x t • α) := by
  unfold valuation_scalar_value
  refine finsum_congr fun P => ?_
  rw [residue_change_of_variable hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem exists_valuation_linear_form {α : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = valuation_scalar_value k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := exists_prescribed_valuation_values hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((valuation_algebra_map k F).smul_mem h hα)]
  rfl

theorem exists_constant_of_pairing_vanishes (B : Isr_100 k F) {α : PadicComplexValuation k F → F} (hα : α ∈ valuation_algebra_map k F)
    (h0 : ∀ h ∈ galois_double_theta_translate (relative_derivation_at k x - B), valuation_scalar_value k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ period_map_absolute_value_bound B := by
  refine exists_constant_approximation hx B hα fun h hh => ?_
  simpa [valuation_scalar_value, mul_comm] using h0 h hh

end w_arith.scalar_extension_condition_1
