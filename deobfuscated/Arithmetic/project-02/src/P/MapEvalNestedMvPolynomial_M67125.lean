module

public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem map_eval_nested_mv_polynomial (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (g ∘ c) (g ∘ x) f := by
  unfold eval_nested_mv_polynomial
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem derivation_eval_nested_polynomial (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (map_eval_nested_mv_polynomial g c x)

private theorem argument_comp {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem section_divisibility_map {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : SectionDivisibilityRelations 𝓜 e c T Θ v) :
    SectionDivisibilityRelations 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [derivation_eval_nested_polynomial] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [argument_comp, map_eval_nested_mv_polynomial] using congrArg g k₁
    · simpa [argument_comp, map_eval_nested_mv_polynomial] using congrArg g k₂
    · simpa [argument_comp, map_eval_nested_mv_polynomial] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem section_divisibility_of_map {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : SectionDivisibilityRelations 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : SectionDivisibilityRelations 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [derivation_eval_nested_polynomial] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [argument_comp, map_eval_nested_mv_polynomial] using k₁
    · simpa [argument_comp, map_eval_nested_mv_polynomial] using k₂
    · simpa [argument_comp, map_eval_nested_mv_polynomial] using k₃
    · simpa using k₄

theorem finite_ring_condition_holds : intermediate_field_polynomial_condition_48 := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' h_exists_135 local_valuation_transfer_of_variable_family
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (combined_variable_assignment c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (combined_variable_assignment c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => h_exists_135 p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let differential_coefficient_eval : γ → _ := fun g => q (X (.inl (.inl g)))
  let period_lattice_pairing_1 : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let h_loc_11387 := q (X (.inr none))
  let h_loc_2068 : Φ → _ := fun f => q (X (.inr (some f)))
  have h_mem_332 : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have h_loc_5539 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : SectionDivisibilityRelations 𝓜 e differential_coefficient_eval period_lattice_pairing_1 h_loc_11387 h_loc_2068 := by
    refine section_divisibility_of_map 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ differential_coefficient_eval = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [h_mem_332]
      exact aeval_X _ _
    have hT : φ' ∘ period_lattice_pairing_1 = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [h_mem_332]
      exact aeval_X _ _
    have hΘ : φ' h_loc_11387 = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [h_mem_332]
      exact aeval_X _ _
    have wed_100 : φ' ∘ h_loc_2068 = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [h_mem_332]
      exact aeval_X _ _
    rw [hc, hT, hΘ, wed_100]
    exact local_valuation_transfer_of_variable_family
  have hc : ψ' ∘ differential_coefficient_eval = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [h_loc_5539]
    exact aeval_X _ _
  have hT : ψ' ∘ period_lattice_pairing_1 = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [h_loc_5539]
    exact aeval_X _ _
  have hΘ : ψ' h_loc_11387 = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [h_loc_5539]
    exact aeval_X _ _
  have wed_100 : ψ' ∘ h_loc_2068 = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [h_loc_5539]
    exact aeval_X _ _
  have := section_divisibility_map 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, wed_100] at this

end w_arith.V.ParametricPolynomialPresentation
