module
public import P.ExistsGluedResidueData_M28044

@[expose] public section

noncomputable section

namespace Corollaries_1.zilber_pink_conjecture_1

namespace open_section_evaluation

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def analytic_function_space (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | Wei_100 Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu wed_100 => ⟨hu.1.add wed_100.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, wed_100.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def truncated_coefficient_linear_map (N : ℕ) : analytic_function_space Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem truncated_coefficient_map_injective (hz : theta_zero_multiplicity_bound_1) {θ : ℂ → ℂ} (hθ : LatticeThetaFunction Λ η θ) (N : ℕ) :
    Function.Injective (truncated_coefficient_linear_map Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem analytic_function_space_rank_le (hz : theta_zero_multiplicity_bound_1) {θ : ℂ → ℂ} (hθ : LatticeThetaFunction Λ η θ) (N : ℕ) :
    Module.rank ℂ (analytic_function_space Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (truncated_coefficient_linear_map Λ η N).rank_le_of_injective (truncated_coefficient_map_injective Λ η hz hθ N)


def witt_filtration_finset_prod (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem witt_filtration_product_mem_growth_space {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (wed_100 : Differentiable ℂ v) :
    witt_filtration_finset_prod u v ∈ exists_polynomial_of_growth := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (wed_100.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem weighted_frame_polynomials_mul {N N' : ℕ} {u v : ℂ → ℂ} (hu : Wei_100 Λ η N u) (wed_100 : Wei_100 Λ η N' v) :
    Wei_100 Λ η (N + N') (u * v) := ⟨hu.1.mul wed_100.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, wed_100.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem weighted_frame_eval {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ exists_polynomial_of_independent_ratios Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : Wei_100 Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ analytic_function_space Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, wed_100, rfl⟩ := hf
    fin_cases i
    · convert (analytic_function_space Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (analytic_function_space Λ η N).smul_mem (u (z 0)) wed_100 using 1
      ext t
      simp
  | zero => exact (analytic_function_space Λ η N).zero_mem
  | add f g _ _ hf hg => exact (analytic_function_space Λ η N).add_mem hf hg
  | smul c f _ hf => exact (analytic_function_space Λ η N).smul_mem c hf

theorem section_space_le_growth_algebra (N : ℕ) : exists_polynomial_of_independent_ratios Λ η N ≤ Subalgebra.toSubmodule exists_polynomial_of_growth := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, wed_100, rfl⟩
  exact witt_filtration_product_mem_growth_space hu.1 wed_100.1

theorem section_space_mul_le_add (N N' : ℕ) : exists_polynomial_of_independent_ratios Λ η N * exists_polynomial_of_independent_ratios Λ η N' ≤ exists_polynomial_of_independent_ratios Λ η (N + N') := by
  rw [exists_polynomial_of_independent_ratios, exists_polynomial_of_independent_ratios, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, wed_100, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', weighted_frame_polynomials_mul Λ η hu hu', weighted_frame_polynomials_mul Λ η wed_100 hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def analytic_bilinear_map (N : ℕ) : analytic_function_space Λ η N →ₗ[ℂ] analytic_function_space Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => witt_filtration_finset_prod u v) (fun u u' v => by ext z; simp [witt_filtration_finset_prod, add_mul])
    (fun c u v => by ext z; simp [witt_filtration_finset_prod, mul_assoc]) (fun u v v' => by ext z; simp [witt_filtration_finset_prod, mul_add])
    (fun c u v => by ext z; simp [witt_filtration_finset_prod]; ring)

theorem section_space_le_tensor_range (N : ℕ) :
    exists_polynomial_of_independent_ratios Λ η N ≤ LinearMap.range (TensorProduct.lift (analytic_bilinear_map Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, wed_100, rfl⟩
  exact ⟨(⟨u, hu⟩ : analytic_function_space Λ η N) ⊗ₜ (⟨v, wed_100⟩ : analytic_function_space Λ η N), by simp [analytic_bilinear_map]; rfl⟩

theorem section_space_rank_le_square (hz : theta_zero_multiplicity_bound_1) {θ : ℂ → ℂ} (hθ : LatticeThetaFunction Λ η θ) (N : ℕ) :
    Module.rank ℂ (exists_polynomial_of_independent_ratios Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := analytic_function_space_rank_le Λ η hz hθ N
  calc Module.rank ℂ (exists_polynomial_of_independent_ratios Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (analytic_bilinear_map Λ η N))) :=
        Submodule.rank_mono (section_space_le_tensor_range Λ η N)
    _ ≤ Module.rank ℂ (analytic_function_space Λ η N ⊗[ℂ] analytic_function_space Λ η N) := rank_range_le _
    _ = Module.rank ℂ (analytic_function_space Λ η N) * Module.rank ℂ (analytic_function_space Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end open_section_evaluation

theorem open_section_evaluation_holds : open_section_evaluation := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨open_section_evaluation.section_space_le_growth_algebra Λ η N hf, open_section_evaluation.weighted_frame_eval Λ η hf⟩,
    open_section_evaluation.section_space_mul_le_add Λ η N, open_section_evaluation.section_space_rank_le_square Λ η hz hθ N⟩

end Corollaries_1.zilber_pink_conjecture_1
