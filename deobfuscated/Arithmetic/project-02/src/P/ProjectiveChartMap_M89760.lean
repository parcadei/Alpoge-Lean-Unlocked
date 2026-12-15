module
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.subfield_derivation_condition
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem projective_chart_map {ω : HomogeneousCoefficientSystem ρ} {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (f : L →ₐ[k] L') {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.projective_chart_condition_1 o x) :
    ω.projective_chart_condition_1 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [← comp_aeval_apply, h.2.2 i, map_zero]⟩

theorem mem_range_of_galois_fixed {C : Type} [Field C] [CharZero C] {z : AlgebraicClosure C}
    (h : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C, τ z = z) :
    z ∈ (algebraMap C (AlgebraicClosure C)).range := by
  haveI : IsGalois C (AlgebraicClosure C) := {}
  have := (InfiniteGalois.mem_bot_iff_fixed z).mpr h
  rwa [IntermediateField.mem_bot] at this

theorem exists_point_of_finite_extension [CharZero k] (hρ : Homogeneous_1 ρ) {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) {C C₁ : Type}
    [Field C] [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    (P : G.FieldValuedPoint C₁) : ∃ Q : G.FieldValuedPoint C, G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) Q =
      ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P := by
  classical
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  set S := ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P with hS
  have hfix : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C,
      G.map hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) S = S := fun τ => by
    let e : (C₁ →ₐ[C] AlgebraicClosure C) ≃ (C₁ →ₐ[C] AlgebraicClosure C) :=
      { toFun := fun σ => (τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        invFun := fun σ => (τ.symm : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        left_inv := fun σ => AlgHom.ext fun c => by simp
        right_inv := fun σ => AlgHom.ext fun c => by simp }
    rw [hS, map_sum]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [G.ring_map_comp_compatible hρ]
    rfl
  obtain ⟨o', z, hz, h_loc_18029⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ (S : ω.FieldValuedPoint (AlgebraicClosure C))
  have h_loc_18088 : ∀ l (τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C), τ (z l) = z l := fun l τ => by
    have h1 := G.base_change_compatibility_map hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) h_loc_18029
    rw [hfix τ] at h1
    obtain ⟨u, -, hu⟩ := h_loc_18029.exists_nonzero_smul_of_common_image h1
    have hu1 : u = 1 := by
      have := congrFun hu o'
      simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_algHom, Pi.smul_apply, smul_eq_mul, hz.2.1,
        map_one, mul_one] at this
      exact this.symm
    have := congrFun hu l
    simpa [hu1] using this
  have hmem : S ∈ (G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C))).range := by
    rw [G.mem_map_range_iff_coeff_mem hρ _ h_loc_18029 hz.2.1]
    intro l
    obtain ⟨c, hc⟩ := mem_range_of_galois_fixed (h_loc_18088 l)
    exact ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hQ⟩

theorem exists_polynomial_for_separable_fibers [CharZero k] (hρ : Homogeneous_1 ρ) {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) {C C₁ : Type} [Field C]
    [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    {o : Fin (r + 1)} {x : Fin (r + 1) → C₁} (hx : ω.projective_chart_condition_1 o x) :
    ∃ (s : Finset (C₁ →ₐ[C] AlgebraicClosure C)) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < s.card ∧
      ω.projective_chart_condition_1 o' y ∧ ∀ (D : Derivation k (AlgebraicClosure C) (AlgebraicClosure C)) a,
        ω.value_1 a o' (fun l => algebraMap C (AlgebraicClosure C) (y l)) D =
          ∑ σ ∈ s, ω.value_1 a o (fun l => σ (x l)) D := by
  classical
  obtain ⟨P, hP⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hx.2.2 ⟨o, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := exists_point_of_finite_extension hρ G (C := C) (P : G.FieldValuedPoint C₁)
  obtain ⟨o', y, hy, h_ne_zero_775⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ (Q : ω.FieldValuedPoint C)
  haveI : Nonempty (C₁ →ₐ[C] AlgebraicClosure C) := ⟨IsAlgClosed.lift⟩
  refine ⟨Finset.univ, o', y, Finset.univ_nonempty.card_pos, hy, fun D a => ?_⟩
  have hQ' := G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) h_ne_zero_775
  refine (G.sum_assignment_terms hρ a D hQ' (projective_chart_map _ hy)).symm.trans ?_
  rw [hQ, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact G.sum_assignment_terms hρ a D (G.base_change_compatibility_map hρ (σ.restrictScalars k) hP) (projective_chart_map (σ.restrictScalars k) hx)

end Corollaries_1.LogCotangent_1.subfield_derivation_condition
