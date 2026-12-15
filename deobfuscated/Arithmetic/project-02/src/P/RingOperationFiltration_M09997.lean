import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace valuation_condition_of_reduction_atlas

open MvPolynomial

abbrev RingOperationFiltration (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) ℂ)

abbrev Ω (n : ℕ) : Type := AlgebraicClosure (RingOperationFiltration n)

def T (n : ℕ) (i : Fin n) : Ω n :=
  algebraMap (RingOperationFiltration n) (Ω n) (algebraMap (MvPolynomial (Fin n) ℂ) (RingOperationFiltration n) (X i))

theorem canonical_transcendence_basis (n : ℕ) : IsTranscendenceBasis ℂ (T n) := by
  have := IsLocalization.isAlgebraic (RingOperationFiltration n) (nonZeroDivisors (MvPolynomial (Fin n) ℂ))
  have h1 : IsTranscendenceBasis ℂ (algebraMap (MvPolynomial (Fin n) ℂ) (RingOperationFiltration n) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).algebraMap_comp
  exact h1.algebraMap_comp (S := RingOperationFiltration n) (A := Ω n)

theorem transcendence_basis_of_val {E : Type} [Field E] [Algebra ℂ E]
    (F : IntermediateField ℂ E) {ι : Type} (v : ι → F)
    (h : IsTranscendenceBasis ℂ (F.val ∘ v)) : IsTranscendenceBasis ℂ v := by
  refine ⟨h.1.of_comp F.val, fun s hs hvs => ?_⟩
  have hinj : Function.Injective F.val := F.val.injective
  have hs1 : AlgebraicIndependent ℂ (F.val ∘ fun x : s => (x : F)) := hs.map' hinj
  have det_eq_weight_two_minor : AlgebraicIndepOn ℂ id (F.val '' s) :=
    (algebraicIndependent_image hinj.injOn).mp hs1
  have h3 := h.2 (F.val '' s) det_eq_weight_two_minor (by rw [Set.range_comp]; exact Set.image_mono hvs)
  rw [Set.range_comp] at h3
  exact Set.image_injective.mpr hinj h3

end valuation_condition_of_reduction_atlas

open valuation_condition_of_reduction_atlas in
theorem valuation_condition_of_reduction_atlas : valuation_mem_of_independent_linear_combination := by
  intro L K _ _ _ _ n τ hX hτ
  obtain ⟨X⟩ := hX
  classical
  let E := IntermediateField.adjoin L (Set.range τ)
  have hgi : Function.Injective ((algebraMap (MvPolynomial (Fin n) ℂ) (RingOperationFiltration n)).comp
      (MvPolynomial.map (algebraMap L ℂ))) :=
    (IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (algebraMap L ℂ).injective)
  let ψ : E →+* Ω n := (algebraMap (RingOperationFiltration n) (Ω n)).comp
    ((IsFractionRing.lift hgi).comp hτ.1.reprField.toRingHom)
  let _ : Algebra E (Ω n) := ψ.toAlgebra
  have : Algebra.IsAlgebraic E K := hτ.isAlgebraic_field
  have : FaithfulSMul E (Ω n) :=
    (faithfulSMul_iff_algebraMap_injective E (Ω n)).mpr ψ.injective
  have : Module.IsTorsionFree E (Ω n) := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree E K := FaithfulSMul.to_isTorsionFree _ _
  let pair_eq_code_of_equality : K →ₐ[E] Ω n := IsAlgClosed.lift
  let base_change_morphism : K →+* Ω n := pair_eq_code_of_equality.toRingHom
  have h_le_170 : ∀ e : E, base_change_morphism (e : K) = ψ e := fun e => pair_eq_code_of_equality.commutes e
  have hL : ∀ a : L, base_change_morphism (algebraMap L K a) = algebraMap ℂ (Ω n) (algebraMap L ℂ a) := by
    intro a
    have h1 : algebraMap L K a = ((algebraMap L E a : E) : K) := rfl
    rw [h1, h_le_170]
    show algebraMap (RingOperationFiltration n) (Ω n) (IsFractionRing.lift hgi (hτ.1.reprField (algebraMap L E a))) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
      (FractionRing (MvPolynomial (Fin n) L)), IsFractionRing.lift_algebraMap]
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hT : ∀ i, base_change_morphism (τ i) = T n i := by
    intro i
    have hmem : τ i ∈ E := IntermediateField.subset_adjoin L _ ⟨i, rfl⟩
    have h1 : τ i = ((⟨τ i, hmem⟩ : E) : K) := rfl
    rw [h1, h_le_170]
    have hr : hτ.1.reprField ⟨τ i, hmem⟩ =
        algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L))
          (MvPolynomial.X i) := by
      apply hτ.1.aevalEquivField.injective
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
        MvPolynomial.aeval_X]
      exact congrArg Subtype.val (hτ.1.aevalEquivField.apply_symm_apply _)
    show algebraMap (RingOperationFiltration n) (Ω n) (IsFractionRing.lift hgi (hτ.1.reprField ⟨τ i, hmem⟩)) = _
    rw [hr, IsFractionRing.lift_algebraMap]
    simp [T]
  let A : IntermediateField ℂ (Ω n) := IntermediateField.adjoin ℂ (Set.range (base_change_morphism ∘ X.x))
  have hA : ∀ k, base_change_morphism k ∈ A := by
    let S : Subfield K := A.toSubfield.comap base_change_morphism
    let right_index_finset : IntermediateField L K := S.toIntermediateField (fun a => by
      show base_change_morphism (algebraMap L K a) ∈ A
      rw [hL]
      exact A.algebraMap_mem _)
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤ right_index_finset :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨b, rfl⟩
        exact IntermediateField.subset_adjoin ℂ _ ⟨b, rfl⟩)
    rw [X.integral_comparison_eq] at hle
    intro k
    exact hle IntermediateField.mem_top
  let φ : K →+* A := base_change_morphism.codRestrict A hA
  refine ⟨A, inferInstance, inferInstance, φ, fun a => ?_, ⟨?_⟩, ?_⟩
  · apply Subtype.ext
    exact hL a
  · refine { M := X.M, x := φ ∘ X.x, x_zero := ?_, x_ne := ?_, integral_comparison_eq := ?_ }
    · simp [X.x_zero]
    · intro b
      exact (map_ne_zero φ).mpr (X.x_ne b)
    · rw [eq_top_iff]
      intro y _
      have hy : (y : Ω n) ∈
          (IntermediateField.adjoin ℂ (Set.range (φ ∘ X.x))).map A.val := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]
        exact y.2
      rw [← SetLike.mem_coe, IntermediateField.coe_map] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have h_loc_3567 : z = y := Subtype.ext hzy
      exact h_loc_3567 ▸ hz
  · apply transcendence_basis_of_val A (φ ∘ τ)
    have h1 : A.val ∘ (φ ∘ τ) = T n := funext fun i => hT i
    rw [h1]
    exact canonical_transcendence_basis n

end w_arith.uniform_bombieri_lang
