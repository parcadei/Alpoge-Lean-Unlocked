module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open AbcStatement_1 NumberField Height MvPolynomial Module
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

def number_field_extension_hypothesis_7 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), Tangent_1 ρ x v → Tangent_1 ρ x v' → v = v'

def jacobian_det_ne_zero_of_specialises : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), Specialises_1 x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def exceptional_of_dependent_specialization : Prop := ∀ G : ℕ → ℕ, Num_100 G → Pol_100.EquivariantRadialContraction G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : RationalShadowApproximation σ) (X : FieldWithFinitelyGeneratedSubfield) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), Sized_1 (G g) X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x' →
  Specialises_1 (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → Exceptional_1 (G^[10] g) (x ∘ .inl)

def exceptional_or_exists_field_valued_point : Prop := ∀ G : ℕ → ℕ, Num_100 G → Pol_100.EquivariantRadialContraction G → log_height_bound_of_nonvanishing G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : RationalShadowApproximation σ) (X : FieldWithFinitelyGeneratedSubfield) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), Sized_1 (G g) X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x' → subgroup_growth_condition (G^[30] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), Specialises_1 (Sum.elim c' x') (Sum.elim c x) →
    Exceptional_1 (G^[60] g) (S.exists_embedding_transcendental_image c (x ∘ .inl)) ∨ ∃ z : FieldValuedPoint X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def exists_tangent_with_bounded_minors : Prop := ∀ G : ℕ → ℕ, Num_100 G → Pol_100.EquivariantRadialContraction G → effective_growth_condition_2 G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : RationalShadowApproximation σ)
  (X : FieldWithFinitelyGeneratedSubfield) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) →
  Sized_1 (G g) X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, Tangent_1 ρ x' v' ∧ (∀ s l, Alg_102 (G^[5] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, Alg_102 (G^[5] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (coordinate_minor x' v' I)

def tangent_coordinates_specialize : Prop := number_field_extension_hypothesis_7 → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : FieldValuedPoint K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent_1 ρ x' v' → Tangent_1 ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def number_field_base_change_condition : Prop := number_field_extension_hypothesis_7 → uniform_polynomial_condition → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  Tangent_1 ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (aev_100 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (der_108 aev_100 (x₀ ∘ I ∘ e)) = coordinate_minor x' v' I

def number_field_compositum_condition : Prop := ∀ G : ℕ → ℕ, Num_100 G → Pol_100.EquivariantRadialContraction G → number_field_extension_condition_74 G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : RationalShadowApproximation σ) (X : FieldWithFinitelyGeneratedSubfield)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (ConstantSectionPresentation : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (aev_100 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (ConstantSectionPresentation i))) → Sized_1 (G g) X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x' →
    (∀ s l, Alg_102 (G^[5] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, Alg_102 (G^[5] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (coordinate_minor x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (der_108 aev_100 (x₀ ∘ I ∘ e)) = coordinate_minor x' v' I) →
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G^[30] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : FieldValuedPoint X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → coset_condition_genus g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          bounded_field_coordinates (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def number_field_extension_condition_119 : Prop := number_field_extension_hypothesis_7 → jacobian_det_ne_zero_of_specialises → exceptional_of_dependent_specialization → exceptional_or_exists_field_valued_point → exists_tangent_with_bounded_minors → tangent_coordinates_specialize →
  number_field_base_change_condition → number_field_compositum_condition → coset_growth_of_vojta_and_lift

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
