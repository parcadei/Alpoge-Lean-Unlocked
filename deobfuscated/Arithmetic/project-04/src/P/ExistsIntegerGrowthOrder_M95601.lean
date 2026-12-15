import P.DifferentiableOnMeromorphicDomain_M71733

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeromorphicDifferentials
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem growth_condition_add (hφ : complex_pullback_growth_condition τ φ a) (hψ : complex_pullback_growth_condition τ ψ b) : complex_pullback_growth_condition τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem growth_condition_smul (c : ℝ) (hφ : complex_pullback_growth_condition τ φ a) : complex_pullback_growth_condition τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem exists_integer_growth_order (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (h : C.boundary_chart_condition β e σ r) {B : X → ℝ}
    (hB : C.SeparatedBasisData B) (i : Fin k) : ∃ a : ℤ, complex_pullback_growth_condition (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have h_mem_2487 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [directional_order_condition.meromorphic_domain_mem_punctured (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := log_norm_difference_bounded (g := fun j => W j ∘ σ i)
    (fun j => meromorphic_at_chart_origin sh hC h (hW j) i) (h_mem_2487.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [h_mem_2487, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem exists_cusp_growth_of_regular (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (h : C.boundary_chart_condition β e σ r) {φ : X → ℝ}
    (hφ : C.regular_real_function φ) (i : Fin k) : ∃ a : ℤ, complex_pullback_growth_condition (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := exists_integer_growth_order sh hC h hB i
  obtain ⟨a', ha'⟩ := exists_integer_growth_order sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using growth_condition_add ha (growth_condition_smul (-1) ha')

theorem exists_cusp_growth_of_meromorphic_unit (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (h : C.boundary_chart_condition β e σ r) {φ : X → ℝ}
    (hφ : C.IsMeromorphicUnitAtCusp φ) (i : Fin k) : ∃ a, complex_pullback_growth_condition (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (exists_integer_growth_order sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, growth_condition_add ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, growth_condition_smul c ha⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeromorphicDifferentials
