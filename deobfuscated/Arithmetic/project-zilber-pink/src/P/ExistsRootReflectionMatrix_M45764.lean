module
public import P.TorusApproximationOfLinearMaps_M92482

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w_arith.AnalyticHypotheses

def SmoothDomainSurjection.exists_root_reflection_matrix (g M : ℕ) : SmoothDomainSurjection g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  matrix_symmetry := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  scalar_ne_zero_of_coord_ne_zero := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  prod_equiv_1 := Equiv.refl _
  exponent := fun _ => 0
  det_cases_1 := 0
  determinant_correction_eq := 0
  indexed_residue_compatibility := fun _ _ h => h
  coordinate_compatibility := fun _ _ h => h
  theta_value_eq_phase_mul := fun _ _ _ => by simp
  matrix_relation_of_row_factorization := fun _ _ _ => by simp
  pointwise_residue_condition := fun _ => by simp

theorem SmoothDomainSurjection.siegel_act {M : ℕ} (Γ : SmoothDomainSurjection g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : Siegel_1 (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := exists_siegel_lift_with_value hτ 1
  have h : Siegel_1 (matrix_of_coordinates (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.matrix_symmetry x, hx] at h

def SmoothDomainSurjection.comp {M : ℕ} (Γ₂ Γ₁ : SmoothDomainSurjection g M) : SmoothDomainSurjection g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  matrix_symmetry := fun x => by
    have h : matrix_of_coordinates (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (matrix_of_coordinates (Γ₁.map x.1)) :=
      Γ₂.matrix_symmetry ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.matrix_symmetry x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (matrix_of_coordinates (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.matrix_symmetry x, mul_assoc]
  scalar_ne_zero_of_coord_ne_zero := fun τ hτ => mul_ne_zero (Γ₁.scalar_ne_zero_of_coord_ne_zero τ hτ) (Γ₂.scalar_ne_zero_of_coord_ne_zero _ (Γ₁.siegel_act hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  prod_equiv_1 := Γ₁.prod_equiv_1.trans Γ₂.prod_equiv_1
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  det_cases_1 := Γ₁.det_cases_1 + Γ₂.det_cases_1
  determinant_correction_eq := Γ₁.determinant_correction_eq + Γ₂.determinant_correction_eq
  indexed_residue_compatibility := fun a s h => Γ₂.indexed_residue_compatibility _ _ (Γ₁.indexed_residue_compatibility a s h)
  coordinate_compatibility := fun a b h => Γ₂.coordinate_compatibility _ _ (Γ₁.coordinate_compatibility a b h)
  theta_value_eq_phase_mul := fun τ hτ a => by
    rw [Γ₁.theta_value_eq_phase_mul τ hτ a, Γ₂.theta_value_eq_phase_mul _ (Γ₁.siegel_act hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  matrix_relation_of_row_factorization := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.matrix_relation_of_row_factorization τ hτ E, Γ₂.matrix_relation_of_row_factorization _ (Γ₁.siegel_act hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  pointwise_residue_condition := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((complex_coordinate_domain g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((complex_coordinate_domain g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) =
        residue_character_component M ^ Γ₂.det_cases_1 * Γ₂.factor (matrix_of_coordinates (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.pointwise_residue_condition ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.pointwise_residue_condition x,
      Γ₁.matrix_symmetry x]
    simp only [pow_add, mul_pow]
    ring

theorem SmoothDomainSurjection.root_reflection_matrix_act (g M : ℕ) : (SmoothDomainSurjection.exists_root_reflection_matrix g M).act = fun τ => τ := rfl

theorem SmoothDomainSurjection.homogeneous_binary_comp_apply {M : ℕ} (Γ₂ Γ₁ : SmoothDomainSurjection g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end w_arith.AbelianHeights_1
