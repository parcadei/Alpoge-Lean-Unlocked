import P.ScaledMulMemFiltration_M32929
import P.MRingComplexityFiltration_M47911

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix NormedSpace
variable {n : ℕ} {L : IntegralLieBracket n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem continuous_exp_smul : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem has_deriv_at_deformation {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem matrix_eq_zero_of_differential_equation : exp (-δ) * exp δ = 1 := by
  simpa using has_deriv_at_deformation δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem exp_conjugation_of_commutator [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using has_deriv_at_deformation δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem continuous_exp_smul_1 : Continuous fun t : 𝕂 => exp (t • δ) := continuous_exp_smul 𝕂 δ
theorem exp_mul_exp_neg : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (matrix_eq_zero_of_differential_equation 𝕂 δ)
variable {δ} in
theorem exp_nilpotent_intertwining (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : SurjectiveParabolicLieEndomorphism L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    exp_conjugation_of_commutator (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, ad_add_3]⟩, fun _ _ => by
      simp only [smul_mulVec, ad_smul_of_comm_ring, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]
end

theorem map_exp_ad_eq_conj (Z : Fin n → 𝕂) : SurjectiveParabolicLieEndomorphism L (exp (ad L 𝕂 Z)) := exp_nilpotent_intertwining (ad_mul_vec_eq_commutator Z)

theorem exp_ad_mem {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ prime_quotient_substitution_relations L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ prime_quotient_substitution_relations L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (continuous_exp_smul_1 _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := homogeneous_system_of_integral_extension L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul_of_comm_ring]
    exact (map_exp_ad_eq_conj _).homogeneous_system_of_integral_extension (exp_mul_exp_neg _) (connectedComponentIn_subset _ _ hy))
  rw [prime_quotient_substitution_relations, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem exp_ad_preserves_locus (D : IsHypersurfacePresentation) (Z : complex_coordinate_condition D.n ℝ) : N.ProductFieldAutomorphism D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (exp_mul_exp_neg _), map_exp_ad_eq_conj Z⟩, fun _ => exp_ad_mem Z⟩

end finite_scale_index.L
