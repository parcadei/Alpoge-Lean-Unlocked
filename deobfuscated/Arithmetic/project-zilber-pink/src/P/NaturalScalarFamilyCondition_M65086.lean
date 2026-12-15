import P.ExistsCongruentLiftOfSmallCoordinates_M63005

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix finite_scale_index.RankedValueSpace
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def BoundedProductRing (t : Fin m → R) : Prop := comm_ring_condition p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def CompatibleTorsionAction (η : R →+* S) (h : R) : Prop := comm_ring_condition p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def NaturalScalarFamilyCondition (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def parity_subring (a : ScaledLaurentMonomialData n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def BoundedCentralizerWitness {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def bounded_product_ring_adic_lifting_condition : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → BoundedProductRing p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ SplitInvariantFrame p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, CompatibleTorsionAction p η h →
    BoundedProductRing p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def representation_family_condition (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : WeightedLieBasis n l) (_ : Fin l → ℤ) (_ : growth_subalgebra.IntegralLieBracketBasis l) {R S : Type} [CommRing R] [CommRing S],
    ScaledLaurentMonomialData n m R → ScaledLaurentMonomialData n m S → (R →+* S) → Prop) : Prop := uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : ScaledLaurentMonomialData _ m R) (b : ScaledLaurentMonomialData _ m S) η, SplitAdicFrameConditions p H Λ a → parity_subring H μ Λ a → BoundedProductRing p a.t → Q p H μ Λ a b η
def intermediate_field_matrix_condition_4 : Prop := representation_family_condition fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.AffineRelationSystem p H μ Λ → CompatibleTorsionAction p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : transform_compatible _ R,
    p ^ (c + (∑ i, I i) / e) • exists_glued_residue_data H a (exists_eventual_affine_exponent I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, NaturalScalarFamilyCondition η (b.φ (b.t i))) → (∀ i j, NaturalScalarFamilyCondition η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', ScaledLaurentMonomialData.AffineRelationSystem p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ ControlledFiberMap p H b φ' (.id S) (G.map η))
def integral_valuation_hypothesis : Prop := representation_family_condition fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, SplitAdicFrameConditions p H Λ b → parity_subring H μ Λ b → BoundedProductRing p b.t → valuation_transform_condition H Λ g → RingBifiltration H μ g →
  (∀ i, differential_transform_compatible H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def small_integral_dedekind_field_condition : Prop := differential_family_condition_3 fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : ScaledLaurentMonomialData _ m' A) (η : R →+* A) g G, b.AffineRelationSystem p H μ Λ →
    (∀ i, differential_transform_compatible H b a (b.d i) (.id A) η g) → ControlledFiberMap p H a b.φ η G → com_120 b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      comm_ring_condition p B → Lift p ψ → ControlledFiberMap p H b ψ x G₁ → ControlledFiberMap p H a ψ (x.comp η) G₂ → com_120 ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → ControlledFiberMap p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, comm_ring_condition p A → Lift p φ → ControlledFiberMap p H a φ x G → differential_family_bound p H μ Λ G' → valuation_transform_condition H Λ g → RingBifiltration H μ g → com_120 φ G' G g →
    (RingBifiltration H μ G ↔ RingBifiltration H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ exists_open_root_multiplicity_bound H μ G' - w * x (exists_open_root_multiplicity_bound H μ a.G)) ∧
  (RingBifiltration H μ a.G → IsUnit (exists_open_root_multiplicity_bound H μ a.G)) ∧
  (IsUnit (exists_open_root_multiplicity_bound H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, ControlledFiberMap p H a φ (.id R) G ∧ RingBifiltration H μ G)
def polynomial_atlas_analytic_regularity : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → comm_ring_condition p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ BoundedCentralizerWitness ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    comm_ring_condition p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → BoundedCentralizerWitness ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end finite_scale_index.SelfAdjointLieProjection
