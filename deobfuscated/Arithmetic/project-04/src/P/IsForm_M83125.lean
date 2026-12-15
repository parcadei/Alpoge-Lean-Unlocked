import P.ProjectiveKobayashiChain_M78943

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1

abbrev GeneratedDegreeBound (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def IsForm_1 (d : ℕ) (F : GeneratedDegreeBound n) : Prop := F.IsHomogeneous d ∧ IsSmoothForm_1 F

def tangent_1 (F : GeneratedDegreeBound n) : Submodule ℂ (GeneratedDegreeBound n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def CompatibleValuedDerivations (d : ℕ) (Φ : ℂ → GeneratedDegreeBound n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def curve_at_point_condition (Φ : ℂ → GeneratedDegreeBound n) (ξ : GeneratedDegreeBound n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def tends_to_order {T : Type} (d : ℕ) (l : Filter T) (Φ : T → GeneratedDegreeBound n) (F : GeneratedDegreeBound n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def vector_family_size {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def local_growth_condition (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure IntertwinerKernelBounds (d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, IsForm_1 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangent_1 F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ coordinate_values : T → GeneratedDegreeBound n) (F η η' : GeneratedDegreeBound n), IsSmoothForm_1 F → tends_to_order d l Φ F →
    tends_to_order d l ξ η → tends_to_order d l coordinate_values η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (coordinate_values t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → GeneratedDegreeBound n) (ξ : Fin p → ℂ → GeneratedDegreeBound n) (η : GeneratedDegreeBound n) (t₀ : ℂ), CompatibleValuedDerivations d Φ t₀ →
    IsSmoothForm_1 (Φ t₀) → (∀ a, CompatibleValuedDerivations d (ξ a) t₀) → curve_at_point_condition Φ η t₀ →
    0 < vector_family_size (fun a => θ (Φ t₀) (ξ a t₀)) →
      local_growth_condition (fun t => vector_family_size fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        local_growth_condition (fun t => vector_family_size fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure HolomorphicMatrixEstimate (d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends IntertwinerKernelBounds d r c θ where
  norm_sub_le_of_small_ball : ∀ (Φ : ℂ → GeneratedDegreeBound n) (η : GeneratedDegreeBound n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsForm_1 d (Φ s)) →
    t ∈ Metric.ball t₀ R → curve_at_point_condition Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ coordinate_values : GeneratedDegreeBound n) (g : GL (Fin n) ℂ), IsForm_1 d F → ξ.IsHomogeneous d → coordinate_values.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val coordinate_values)⟫_ℂ = ⟪θ F ξ, θ F coordinate_values⟫_ℂ

def rational_matrix_bound : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  HolomorphicMatrixEstimate d r c θ

end SmoothHypersurfaces_1
