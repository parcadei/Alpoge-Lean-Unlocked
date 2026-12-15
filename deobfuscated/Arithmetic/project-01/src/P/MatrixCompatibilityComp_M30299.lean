import P.PeriodMatrixCompatibility_M53693
import P.ProjCompSmulAdd_M88826
import P.PrimeQuotientSubstitutionRelations_M39144

open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData
open int_106
open scoped InnerProductSpace
noncomputable section
namespace finite_place_sum

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Equ_100} [NumberField M] {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}

theorem linear_substitution_identity : period_matrix_compatibility Ω Ω (LinearMap.id : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem matrix_compatibility_comp {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n'}
    {ψ : auxiliary_index_type n' →ₗ[ℚ] auxiliary_index_type m} (k : period_matrix_compatibility Ω Ω' φ) (k' : period_matrix_compatibility Ω' W ψ) : period_matrix_compatibility Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : auxiliary_index_type (m i) →ₗ[ℚ] auxiliary_index_type (Σ i, m i) where
  toFun a := flat_bound_of_surjective_tests (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem projection_injection_single (i j : ι) (a : auxiliary_index_type (m j)) : proj_comp_smul_add i (inj j a) = Pi.single (M := fun i => auxiliary_index_type (m i)) j a i :=
  rfl

theorem block_diagonal_projection_compatible (i : ι) : period_matrix_compatibility (blockDiagonal' W) (W i) (proj_comp_smul_add i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (block_diagonal_scale_component (chain_of_injective_reindexing a) i).symm⟩

theorem block_diagonal_compatibility_1 (i : ι) : period_matrix_compatibility (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (block_diagonal_scale_component (Ω := W) (chain_of_injective_reindexing (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => period_add_monoid_hom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem projection_sigma_linear_map (y : ∀ i, auxiliary_index_type (m i) →ₗ[ℚ] auxiliary_index_type (m i)) (i a) : proj_comp_smul_add i (sigma_linear_map y a) = y i (proj_comp_smul_add i a) := rfl

end

end finite_place_sum

end
