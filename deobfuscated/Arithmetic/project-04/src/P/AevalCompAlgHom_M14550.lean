module
public import P.TwistedDerivative_M05115

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
open w_arith.V w_arith.V.EffectiveForm_1

namespace archimedean_condition

private theorem aeval_comp_alg_hom {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem algebraic_size_invariant_under_equivalence {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : Alg_102 g (f ∘ y) (f x) ↔ Alg_102 g y x := by
  have wed_100 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold Alg_102 Exceptional_1
  simp only [wed_100, aeval_comp_alg_hom, map_eq_zero_iff f hf]

theorem derivation_jacobian_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : der_108 D' (f ∘ u) = f (der_108 D u) := by
  unfold der_108
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem map_derivation_coordinate {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : twisted_derivative D' (f ∘ τ) b (f u) = f (twisted_derivative D τ b u) := by
  unfold twisted_derivative
  rw [map_div₀, ← derivation_jacobian_map f D D' hD, ← derivation_jacobian_map f D D' hD, Function.comp_update]

end archimedean_condition

open archimedean_condition in
theorem number_field_absolute_value_condition_53 : archimedean_condition_of_polynomial_family := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : FinitelyIndexedField := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have h_loc_1220 : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [h_loc_1220]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have extended_function_family : E'.Inv_100 g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (algebraic_size_invariant_under_equivalence ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have h_loc_2086 : der_108 D' (ι ∘ τ) ≠ 0 := by
    rw [derivation_jacobian_map ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have h_loc_18716 : ∀ f ∈ gen (ι ∘ c), Alg_102 (G g) E'.y f →
      valuation_le_one_and_strict_if_unit_value O strict (twisted_derivative D' (ι ∘ τ) b f) f := by
    intro f hf pairing_sub_left
    rw [h_loc_1220] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change Alg_102 _ (ι ∘ E.y) (ι f₀) at pairing_sub_left
    change valuation_le_one_and_strict_if_unit_value O strict (twisted_derivative D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [map_derivation_coordinate ι D D' hD']
    exact hgen f₀ hf₀ ((algebraic_size_invariant_under_equivalence ι hι _ E.y f₀).1 pairing_sub_left)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO extended_function_family h_loc_2086 strict h_loc_18716 (ι x) halg
    ((algebraic_size_invariant_under_equivalence ι hι g E.y x).2 hxs)
  rwa [map_derivation_coordinate ι D D' hD'] at key

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
