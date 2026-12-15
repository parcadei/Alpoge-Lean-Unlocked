import P.RelativeFunctionFieldCondition_M29161
import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.UniformTestBounds

open Module IntermediateFieldIndependence_2 DynamicalSetting_1 SmoothCurve_1 Scheme IsLocalRing

set_option linter.unusedVariables false

def derivation_scalar_integrality {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def GradedCoefficientSystem : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), relative_derivation_condition_1 δ → mordell_derivation_hypothesis δ → derivation_scalar_integrality (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def ideal_relation_condition (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure ValuationPatchCover : Prop where
  patch : ∀ i, HomogeneousCoordinateCompatibility O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.UniformSectionFrameBounds O W → ∃ i, (B i : Set K) ⊆ W
  aev_100 : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring base_field), derivation_scalar_integrality (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), SmoothCurve_1.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  perturbed_intersection_bound : ∀ i j, ideal_relation_condition (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  relative_function_field_iff_valuation_patch_cover : ∀ W : ValuationSubring K, Scheme.UniformSectionFrameBounds O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ ideal_relation_condition (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def local_frame_compatibility (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F base_field] [Algebra K₀ K]
    [Algebra base_field K] (_ : Frame base_field K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring base_field),
    (O →+* Q) → Prop) : Prop := derivation_frame_principle fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring base_field) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F base_field a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : base_field) = algebraMap F base_field a) → p X d O Q ι

def FiberDegreeCompatibility : Prop := local_frame_compatibility fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, HomogeneousCoordinateCompatibility O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : Place_1 base_field K) (π : B →+* Q),
    ∀ b : B, P.finrank_le_sum_local_contributions 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra base_field K] (B : Set K₀)
    (Q : ValuationSubring base_field) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap base_field K '' Q)

def RationalUltrascale : Prop := local_frame_compatibility fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, HomogeneousCoordinateCompatibility O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.UniformSectionFrameBounds O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : Place_1 base_field K, (∀ b ∈ B, P.finrank_le_sum_local_contributions 0 (algebraMap K₀ K b)) → P.finrank_le_sum_local_contributions 0 h) → ∃ (κ : base_field)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap base_field K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap base_field K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap base_field K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : base_field) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := local_frame_compatibility fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  ValuationPatchCover O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), Dua_100 O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def modular_independence_condition_2 : Prop := GradedCoefficientSystem
def scheme_valuation_condition_3 : Prop := Ari_101 → Bou_101 → FiberDegreeCompatibility
def ultrascale_valuation_submodule_condition : Prop := Ari_101 → Bou_101 → RationalUltrascale
def valuation_extension_condition_5 : Prop := Ari_101 → Bou_101 → FiberDegreeCompatibility → RationalUltrascale → Core

end w_arith.ValuedFieldExtensions_5.UniformTestBounds
