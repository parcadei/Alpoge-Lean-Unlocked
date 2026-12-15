module
public import P.ComplexLevelCoefficient_M43957

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private lemma eval_comp_eq_eval_map {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma mem_eval_kernel_iff_pointwise_zero {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [eval_comp_eq_eval_map, Pi.zero_apply]

theorem theta_level_of_positive_level : arithmetic_polynomial_relation := by
  intro hcyc ring_hom_ext_of_surjective_mod g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk galois_compatibility_of_surjective_hom σ hσ
  obtain ⟨φ, hφ⟩ := ring_hom_ext_of_surjective_mod L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have h_loc_8490 : φ (complex_level_coefficient M 1) = complex_level_coefficient M k := by
    rw [← hζ₁, hφ, galois_compatibility_of_surjective_hom ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', h_loc_13536, hrel⟩ := hconj φ k hk h_loc_8490 σ hσ τ hτ
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ infinite_place_bounds_1, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, period_relation_ideal, twisted_theta_relation_ideal, mem_eval_kernel_iff_pointwise_zero,
      mem_eval_kernel_iff_pointwise_zero, hrel, map_map, hcomp]
  · rw [h_loc_13536, h_ne_zero_697]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end w_arith.AbelianHeights_1
