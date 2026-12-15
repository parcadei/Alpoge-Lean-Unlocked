import P.PolynomialSystemAtPoint_M38215

namespace AbelianSetting_1

namespace intermediate_number_field_bound_1

open MvPolynomial

theorem vanishing_of_common_zeros {k E L : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] [Field L]
    [Algebra k L] {N : ℕ} (S : Set (MvPolynomial (Fin N) k)) (x : Fin N → L) (hx : ∀ s ∈ S, aeval x s = 0)
    (a : MvPolynomial (Fin N) k) (ha : ∀ y : Fin N → E, (∀ s ∈ S, aeval y s = 0) → aeval y a = 0) :
    aeval x a = 0 := by
  classical
  by_contra hxa
  set σ := Fin N ⊕ Unit
  let φ : MvPolynomial σ k →ₐ[k] L := aeval (Sum.elim x fun _ => (aeval x a)⁻¹)
  let I : Ideal (MvPolynomial σ k) :=
    Ideal.span ((rename Sum.inl '' S) ∪ {rename Sum.inl a * X (Sum.inr ()) - 1})
  have h_le_494 : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro p (⟨s, hs, rfl⟩ | hp)
    · simp [φ, aeval_rename, Function.comp_def, hx s hs]
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      simp [φ, aeval_rename, Function.comp_def, hxa]
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ k) ∈ RingHom.ker φ := h_le_494 (h ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨InvolutionPreservingRepresentation, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : Field (MvPolynomial σ k ⧸ InvolutionPreservingRepresentation) := Ideal.Quotient.field InvolutionPreservingRepresentation
  haveI : Algebra.FiniteType k (MvPolynomial σ k ⧸ InvolutionPreservingRepresentation) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k InvolutionPreservingRepresentation)
      (Ideal.Quotient.mkₐ_surjective k InvolutionPreservingRepresentation)
  haveI : Module.Finite k (MvPolynomial σ k ⧸ InvolutionPreservingRepresentation) :=
    finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ InvolutionPreservingRepresentation) := inferInstance
  let ψ : MvPolynomial σ k →ₐ[k] E :=
    (IsAlgClosed.lift (R := k) (S := MvPolynomial σ k ⧸ InvolutionPreservingRepresentation) (M := E)).comp (Ideal.Quotient.mkₐ k InvolutionPreservingRepresentation)
  have hψ : ∀ p ∈ InvolutionPreservingRepresentation, ψ p = 0 := fun p hp => by
    simp [ψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have h_loc_24539 : ∀ p ∈ I, ψ p = 0 := fun p hp => hψ p (hIM hp)
  have h_loc_7442 : ψ = aeval (ψ ∘ X) := aeval_unique ψ
  let y : Fin N → E := fun i => ψ (X (Sum.inl i))
  have hy : ∀ p : MvPolynomial (Fin N) k, aeval y p = ψ (rename Sum.inl p) := fun p => by
    rw [h_loc_7442, aeval_rename]; rfl
  have hyS : ∀ s ∈ S, aeval y s = 0 := fun s hs => by
    rw [hy]; exact h_loc_24539 _ (Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩))
  have h0 := h_loc_24539 (rename Sum.inl a * X (Sum.inr ()) - 1)
    (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
  rw [map_sub, map_mul, map_one, ← hy, ha y hyS, zero_mul, zero_sub] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

end intermediate_number_field_bound_1

end AbelianSetting_1
