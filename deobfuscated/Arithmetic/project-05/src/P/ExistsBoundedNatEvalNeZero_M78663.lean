module
public import P.GrowthDualityHypotheses_M48503
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation)

theorem exists_bounded_nat_eval_ne_zero_1 {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem FieldPointCoordinateData.prime_ideal_base_change_bound {G : ℕ → ℕ} (hG : Num_100 G) (h_lt_654 : prime_ideal_bound_1 G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.FieldPointCoordinateData g θ P o ξ C) :
    ∃ (Q : S.G.FieldValuedPoint C) (η : Fin (S.r + 1) → C), S.ω.projective_chart_condition_1 o η ∧ Q.BaseChangeCompatibility η ∧
      (∀ l, Alg_102 (G (G (2 * g))) Γ.u (η l)) ∧ is_specialization_over C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, h_ne_zero_861, h_mem_1346, hA⟩ := h_lt_654 (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, h_loc_24499⟩ := exists_bounded_nat_eval_ne_zero_1 h_ne_zero_861 h_mem_1346
  obtain ⟨η, h_loc_22427, commuting_matrix_polynomial_relation⟩ := hA _ c (hG.weight_lt_of_boundary_bound _).le hc h_loc_24499
  have hspec : is_specialization_over C ξ η := fun q hq => by
    simpa [aeval_rename] using commuting_matrix_polynomial_relation (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, h_loc_23709, hρ⟩ := Γ.reindex_auxiliary_polynomial
  have h_loc_2235 : η o = 1 := by
    have h := hspec (X o - 1) (by simp [h_loc_23709])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_loc_913 : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.FieldValuedPoint C, Q.BaseChangeCompatibility η :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_loc_913 ⟨o, hΛ, by rw [h_loc_2235]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, h_loc_2235, h_loc_913⟩, hQ, h_loc_22427, hspec⟩

end Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation
