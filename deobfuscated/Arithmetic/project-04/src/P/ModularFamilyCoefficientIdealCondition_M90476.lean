module
public import P.BivariateQExpansionIdeal_M91845
public import P.HasSumBivariateProduct_M27732
public import P.TenVariableDegreeInduction_M52701

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem modular_family_coefficient_ideal_condition (I : Ideal A) {ι : Type*} [Fintype ι]
    {F : ι → ℍ → ℍ → ℂ} {N a b : ℕ} {c : ι → ℕ → ℕ → A} (hN : 0 < N)
    (hF : ∀ γ δ : SL(2, ℤ), ∃ π : Equiv.Perm ι, ∀ i τ σ, F i (γ • τ) (δ • σ) = F (π i) τ σ)
    (hc : ∀ i m n, c i m n ∈ I) (he : ∀ i, has_bivariate_q_expansion N a b (c i) (F i)) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 2) A, P.degreeOf 0 ≤ k * a / N ∧ P.degreeOf 1 ≤ k * b / N ∧
      (∀ s, P.coeff s ∈ I ^ k) ∧ ∀ τ σ, (Finset.univ.val.map fun i ↦ F i τ σ).esymm k =
        MvPolynomial.aeval ![upper_half_plane_value_2 τ, upper_half_plane_value_2 σ] P := by
  classical
  obtain ⟨e, h_mem_1277, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := has_bivariate_q_expansion.exists_q_expansion_ideal_pow I hc he k
  have key : ∀ (γ δ : SL(2, ℤ)) τ σ, (Finset.univ.val.map fun i ↦ F i (γ • τ) (δ • σ)).esymm k =
      (Finset.univ.val.map fun i ↦ F i τ σ).esymm k := by
    intro γ δ τ σ
    obtain ⟨π, hπ⟩ := hF γ δ
    have h_le_562 : Multiset.map π Finset.univ.val = Finset.univ.val := by
      simp
    simp only [hπ]
    rw [show (fun i ↦ F (π i) τ σ) = (fun i ↦ F i τ σ) ∘ π from rfl, ← Multiset.map_map, h_le_562]
  refine bivariate_q_expansion_ideal (I ^ k) hN (fun γ τ σ ↦ ?_) (fun γ τ σ ↦ ?_) h_mem_1277 parabolic_lie_automorphism_exp_of_nilpotent_ad
  · simpa using key γ 1 τ σ
  · simpa using key 1 γ τ σ

end ModularForm
