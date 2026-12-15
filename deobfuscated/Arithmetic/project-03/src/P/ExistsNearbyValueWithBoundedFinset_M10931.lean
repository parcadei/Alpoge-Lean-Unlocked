module
public import P.AlgebraicRootBasisBound_M82448

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}

variable (η) in
def exists_nearby_value_with_bounded_finset (σ : F →+* ℂ) (τ : ℂ) : Set (K →+* ℂ) := {φ | φ.comp (algebraMap F K) = σ ∧ φ η.T = τ}

variable {σ : F →+* ℂ} {τ : ℂ}

private theorem transcendental_complex_specialization (σ : F →+* ℂ) {τ : ℂ} (hτ : Transcendental ℚ τ) :
    letI := σ.toAlgebra; Transcendental F τ := by
  let := σ.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact (Algebra.IsAlgebraic.transcendental_iff ℚ F).mp hτ
theorem adjoin_relation_factorization (η : Frame F K) (σ : F →+* ℂ) (hτ : Transcendental ℚ τ) :
    ∃ φ : Fin η.residue_degree_eq_finrank_of_surjective → K →+* ℂ, Set.range φ = η.exists_nearby_value_with_bounded_finset σ τ ∧ ∀ u, η.plane_parametrization_condition u →
      (η.polynomial_of_adjoin_element u).eval₂ σ τ = ∑ a, φ a u ∧
      (η.adjoin_relation_polynomial u).map (eval₂RingHom σ τ) = ∏ a, (X - C (φ a u)) := by
  classical
  let : Algebra F ℂ := σ.toAlgebra
  have h_mem_715 : Transcendental F τ := transcendental_complex_specialization σ hτ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let ψ : F⟮η.T⟯ →ₐ[F] ℂ := (IntermediateField.val _).comp
    ((RatFunc.algEquivOfTranscendental τ h_mem_715).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental η.T η.transcendental).symm.toAlgHom)
  have hψ : ψ (AdjoinSimple.gen F η.T) = τ := by simp [ψ]
  have h_ne_zero_705 : ∀ Q : F[X], ψ (aeval (AdjoinSimple.gen F η.T) Q) = Q.eval₂ σ τ := by
    intro Q
    rw [← aeval_algHom_apply, hψ]
    rfl
  let : Algebra F⟮η.T⟯ ℂ := ψ.toAlgebra
  have hcard := AlgHom.card F⟮η.T⟯ K ℂ
  let e : Fin η.residue_degree_eq_finrank_of_surjective ≃ (K →ₐ[F⟮η.T⟯] ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a ↦ (e a : K →+* ℂ), ?_, fun u hu ↦ ⟨?_, ?_⟩⟩
  · ext φ
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨RingHom.ext fun c ↦ ?_, ?_⟩
      · change e a (algebraMap F⟮η.T⟯ K (algebraMap F F⟮η.T⟯ c)) = σ c
        rw [AlgHom.commutes]
        exact ψ.commutes c
      · change e a (algebraMap F⟮η.T⟯ K (AdjoinSimple.gen F η.T)) = τ
        rw [AlgHom.commutes]
        exact hψ
    · rintro ⟨h1, h2⟩
      let h_loc_16651 : K →ₐ[F] ℂ := { φ with commutes' := fun c ↦ RingHom.congr_fun h1 c }
      have hχ : h_loc_16651.comp (IntermediateField.val _) = ψ := by
        refine IntermediateField.adjoin_algHom_ext F fun x hx ↦ ?_
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact h2.trans hψ.symm
      let φ' : K →ₐ[F⟮η.T⟯] ℂ := { φ with commutes' := fun r ↦ DFunLike.congr_fun hχ r }
      exact ⟨e.symm φ', by simp only [Equiv.apply_symm_apply]; rfl⟩
  · rw [← h_ne_zero_705, ← hu.trace_power_specialization]
    change algebraMap F⟮η.T⟯ ℂ _ = _
    rw [trace_eq_sum_embeddings ℂ]
    exact (e.sum_comp fun ρ ↦ ρ u).symm
  · have h_loc_16034 : eval₂RingHom σ τ = (ψ : F⟮η.T⟯ →+* ℂ).comp (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom :=
      RingHom.ext fun Q ↦ (h_ne_zero_705 Q).symm
    rw [h_loc_16034, ← Polynomial.map_map, hu.map_adjoin_relation]
    change (Algebra.lmul F⟮η.T⟯ K u).charpoly.map (algebraMap F⟮η.T⟯ ℂ) = _
    rw [charpoly_lmul_map_eq_prod_1]
    exact (e.prod_comp fun ρ ↦ X - C (ρ u)).symm

end Frame

end w_arith.scalar_extension_condition_1
