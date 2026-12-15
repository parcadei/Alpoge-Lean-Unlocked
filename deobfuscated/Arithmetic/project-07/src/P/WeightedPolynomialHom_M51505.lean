module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def weighted_polynomial_hom (k : ℕ) (f : ℍ → ℂ) : ℍ × ℂ → ℂ := fun x => x.2 ^ k * f x.1

noncomputable def jacobi_slash_action (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) : ℍ × ℂ → ℂ :=
  fun x => F (γ • x.1, x.2 / (((γ 1 0 : ℤ) : ℂ) * (x.1 : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

noncomputable def augmented_weighted_family {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : ι ⊕ Fin 2 → ℍ × ℂ → ℂ :=
  Sum.elim (fun i => weighted_polynomial_hom (k i) (g i)) ![weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆]

noncomputable def weighted_modular_subalgebra {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : Subalgebra ℂ (ℍ × ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (augmented_weighted_family k g))

noncomputable def graded_generator {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) : weighted_modular_subalgebra k g :=
  ⟨augmented_weighted_family k g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def exists_translate_of_invariant_agreement : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (B : Type) [CommRing B] [Algebra ℂ B] [MulSemiringAction G B]
    [SMulCommClass G ℂ B] (φ ψ : B →ₐ[ℂ] ℂ), H.FiniteIndex → (∀ h ∈ H, ∀ b : B, h • b = b) →
    (∀ b : B, (∀ g : G, g • b = b) → φ b = ψ b) → ∃ g : G, ∀ b, φ (g • b) = ψ b

def exists_weighted_eisenstein_polynomial_1 : Prop :=
  ∀ (w : ℕ) (f : ModularForm 𝒮ℒ w), ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
    ∀ τ, f τ = MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P

def modular_span_stable_1 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    ∀ F ∈ weighted_modular_subalgebra k (fun i => g i), ∀ γ : SL(2, ℤ),
      jacobi_slash_action γ F ∈ weighted_modular_subalgebra k (fun i => g i) ∧ (γ ∈ Gamma N → jacobi_slash_action γ F = F)

def invariant_weighted_modular_form_decomposition : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ weighted_modular_subalgebra k (fun i => g i), (∀ γ : SL(2, ℤ), jacobi_slash_action γ F = F) →
      ∃ (W : ℕ) (f : ∀ w : ℕ, ModularForm 𝒮ℒ w), ∀ x : ℍ × ℂ,
        F x = ∑ w ∈ Finset.range (W + 1), x.2 ^ w * f w x.1

def polynomial_specialization_condition_47 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ weighted_modular_subalgebra k (fun i => g i), (∀ γ : SL(2, ℤ), jacobi_slash_action γ F = F) →
      F ∈ Algebra.adjoin ℂ {weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆}

def specialization_of_weighted_eisenstein : Prop := exists_weighted_eisenstein_polynomial_1 → invariant_weighted_modular_form_decomposition → polynomial_specialization_condition_47

def modular_relation_preserved_by_rename_and_map : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ P : MvPolynomial (ι ⊕ Fin 2) ℂ, MvPolynomial.aeval (augmented_weighted_family k fun i => g i) P = 0 →
      MvPolynomial.aeval (augmented_weighted_family k fun i => g i)
        (MvPolynomial.rename (Sum.map u id) (P.map (σ : ℂ →+* ℂ))) = 0

def polynomial_elimination_condition_56 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι) (τ : ℍ) (μ : ℂ), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∃ ψ : weighted_modular_subalgebra k (fun i => g i) →ₐ[ℂ] ℂ,
      (∀ i, ψ (graded_generator k (fun i => g i) (.inl (u i))) = σ (μ ^ k i * g i τ)) ∧
      ψ (graded_generator k (fun i => g i) (.inr 0)) = σ (μ ^ 4 * ModularForm.E₄ τ) ∧
      ψ (graded_generator k (fun i => g i) (.inr 1)) = σ (μ ^ 6 * ModularForm.E₆ τ)

def elimination_of_polynomial_substitution : Prop := modular_relation_preserved_by_rename_and_map → polynomial_elimination_condition_56

def weierstrass_reduction_of_elimination : Prop := exists_translate_of_invariant_agreement → modular_span_stable_1 → polynomial_specialization_condition_47 → polynomial_elimination_condition_56 → modular_form_conjugation_condition

end w_arith.Variants_1.is_surjective_mod_prime
