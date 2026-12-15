module
public import P.IntegralPeriodMatrixComparison_M30550
public import P.ExistsBoundedKernelGenerators_M13572

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {E : F[X][Y]}
  (hE : PlaneFunctionFieldPresentation x y E) (h_mem_2178 : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b)
include hG hE h_mem_2178

theorem PlaneFunctionFieldPresentation.exists_bounded_relation_generators {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, algebraic_approximation_bound F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (field_weight_filtration F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := PlaneFunctionFieldPresentation.integral_period_matrix_comparison hG hE h_mem_2178 hι hu
  obtain ⟨z, hzs, hz⟩ := exists_bounded_kernel_generators hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end w_arith.scalar_extension_condition_1
