import P.IsIntegralOfPrimeLocalTests_M51818
import P.HomogeneousValuationTests_M35042
import P.ExistsBoundedConjugateCocharacter_M36762

noncomputable section

open Matrix IntermediateField Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open DynamicalSetting_1 (base_field)

namespace ProjectiveVarieties_1.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def valuation_multiplicity_condition (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def IsTerm (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → OrthogonalTripotentDecomposition (k := k) u D → ∀ I,
  O.valuation (sum_bilinear_columns_mul_transpose π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def ContainsSpecialLinear_1 (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, ConvexEquivariantParametrization D μ M (fun O => (ht x O)⁻¹) g

def SmoothValuationAtlas (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, weighted_witt_matrix_condition (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, siegel_uniformization_1 O π → EtaleSolution D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → ConvexEquivariantParametrization D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure CompatibleValuedDerivations (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i) ∧ OrthogonalTripotentDecomposition u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure LocalGermData (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : NonarchimedeanPlaceFamily E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, CompatibleValuedDerivations (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def LocalGermData.co (X : LocalGermData k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def LocalGermData.height_1 (X : LocalGermData k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x i)))

structure IndependentDerivationEstimates (X : LocalGermData k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  matrix_condition_2 : local_matrix_family_condition X.A c
  slope : matrix_family_valuation_condition X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def exists_glued_residue_data {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def derivation_tuple_condition {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x)) ^ N ∧ b j ∈ Submodule.span k (range (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → exists_glued_residue_data η a b w = 0) → ∀ w, exists_glued_residue_data η a b w = 0

end Defs

def universal_derivation_condition_1 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, OrthogonalTripotentDecomposition z D → valuation_multiplicity_condition k y μ → Q k E n q z D y μ

def PolynomialReconstructionConditions : Prop := universal_derivation_condition_1 fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, SmoothValuationAtlas D μ 𝒜

def domination_or_nonnegative_separator : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def exists_normalized_nonarchimedean_extension : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → siegel_uniformization_1 O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), extension_valuation_condition k E → is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), CompatibleValuedDerivations O μ v F ξ

def repeated_integral_tuple_data_nonempty : Prop := universal_derivation_condition_1 fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → ContainsSpecialLinear_1 D μ x ∨ ∃ X : LocalGermData k (AlgebraicClosure E) n μ,
    local_matrix_family_condition X.A (X.co z) ∧ X.height_1 x = 1 ∧ finrank_adjoin_le_card_of_galois_labels X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def universal_local_germ_condition (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : LocalGermData k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : LocalGermData k (AlgebraicClosure E) n μ), OrthogonalTripotentDecomposition (k := k) z D → local_matrix_family_condition X.A (X.co z) →
    Q k E n z μ X

def point_family_bound : Prop := universal_local_germ_condition fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  IsTerm k z μ (fun O => (ht x O)⁻¹) π → 0 < X.height_1 x → ¬ matrix_family_valuation_condition X.A (X.co z) univ 0

def exists_lower_rank_derivation_estimates : Prop := universal_local_germ_condition fun k E _ _ _ n z _ X => finrank_adjoin_le_card_of_galois_labels X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ matrix_family_valuation_condition X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ IndependentDerivationEstimates X η c ε

def NormalizedMomentBounds : Prop := universal_local_germ_condition fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  IndependentDerivationEstimates X η c ε → derivation_tuple_condition η x

def finrank_span_pow_bound_by_trdeg : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x)) ^ N) ≤ C * (N + 1) ^ n

def derivation_family_principle (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), OrthogonalTripotentDecomposition (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, exists_glued_residue_data η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def Count_1 : Prop := derivation_family_principle fun _ _ _ _ _ n r z η => derivation_tuple_condition η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def absolute_value_valuation_compatibility_1 : Prop := derivation_family_principle fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ extension_valuation_condition k Ω ∧
    GeometricReductionHypotheses Ω E ∧ OrthogonalTripotentDecomposition y D

def absolute_value_valuation_compatibility : Prop := PrimeFamilyCompatibility fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), OrthogonalTripotentDecomposition (k := k) z D → OrthogonalTripotentDecomposition (k := Ω) y D' → π ≠ 0 → IsTerm k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ IsTerm Ω y μ w π'

def valuation_bound_condition : Prop := universal_derivation_condition_1 fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → ContainsSpecialLinear_1 D μ x → TorsionUniformization_1 D μ

def valued_derivation_principle (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [IsScalarTower base_field Ω R]
  (d r q : ℕ) t z D y μ, extension_valuation_condition base_field Ω → IsTranscendenceBasis base_field t → OrthogonalTripotentDecomposition z D → GeometricReductionHypotheses Ω R → valuation_multiplicity_condition Ω y μ → TorsionUniformization_1 D μ →
    Q Ω R d r q t z D y μ

def valuation_norm_bound_2 : Prop := valued_derivation_principle fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : filtered_power_submodule Ω R, DerivationEmbeddingInvariance base_field ν t z D ∧
  (∀ O, DualDerivationBasis Ω O → ν.tendsto_of_flat_valuation_transfer O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def derivation_valuation_condition (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    ConvexEquivariantParametrization D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, is_valuation_minimal k O u i → ¬ ValuedFieldExtensions_6.Over Ω O →
      EtaleSolution D O (m * (s + 1)) G (O.valuation (γ O))

def weighted_sum_mem_valuation_subring : Prop := valued_derivation_principle fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), embedding_family_condition base_field Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    OrthogonalTripotentDecomposition (k := base_field) (UniformBounds_1.Z t z ι) D → (∀ O, DualDerivationBasis base_field O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      EtaleSolution D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, ValuedFieldExtensions_6.Over base_field O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def absolute_value_extension_condition_35 : Prop := differential_certificate_induction fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), extension_valuation_condition k Ω → IsTranscendenceBasis k t → OrthogonalTripotentDecomposition y D → GeometricReductionHypotheses Ω R → ∀ (O : ValuationSubring R) i₀,
    is_valuation_minimal k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, embedding_family_condition k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | is_valuation_minimal k O' (UniformBounds_1.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (siegel_uniformization_1 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, OrthogonalTripotentDecomposition (k := k) (UniformBounds_1.Z t y ι) D → ∀ a, weighted_witt_matrix_condition (D a) O' univ)

def PolynomialEliminationData : Prop := valued_derivation_principle fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => derivation_valuation_condition base_field D μ

def absolute_value_extension_property_1 : Prop := universal_local_germ_condition fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → IndependentDerivationEstimates X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → OrthogonalTripotentDecomposition y D → ¬ derivation_valuation_condition k D μ

def subfield_valuation_condition_2 : Prop := universal_derivation_condition_1 fun k E _ _ _ n _ z D _ μ => ∀ [Algebra base_field k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), extension_valuation_condition base_field k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    IsTerm k z μ (fun O => (ht x O)⁻¹) π → ContainsSpecialLinear_1 D μ x

def field_tower_predicate_condition_1 (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := PrimeFamilyCompatibility fun k E K _ _ _ _ _ _ => extension_valuation_condition k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def absolute_value_condition_53 : Prop := field_tower_predicate_condition_1 fun k E K _ _ _ _ _ _ p r => ∀ (h_loc_21430 : ValuationSubring E) (u : Fin p → E) i, is_valuation_minimal k h_loc_21430 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = h_loc_21430 ∧
    is_valuation_minimal k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      is_valuation_minimal k O u' i' → O.comap (algebraMap E K) = h_loc_21430 → ∃ w : Fin r → K, is_valuation_minimal k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def indexed_field_extension_principle : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, is_valuation_minimal k O u i → OrthogonalTripotentDecomposition (k := k) u D → siegel_uniformization_1 O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def valuation_subring_index_condition {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  siegel_uniformization_1 (O.comap (algebraMap E K)) π₀ → siegel_uniformization_1 O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def exists_index_bounded_multiplicities : Prop := field_tower_predicate_condition_1 fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), is_valuation_minimal k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over k O →
      valuation_subring_expansion_condition k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, valuation_multiplicity_condition k y μ ∧ IsTerm k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, valuation_subring_index_condition (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def dedekind_ideal_condition_13 : Prop := field_tower_predicate_condition_1 fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], OrthogonalTripotentDecomposition (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), is_valuation_minimal k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), valuation_multiplicity_condition k y μ → (∀ O ∈ ℬ, ∃ e, valuation_subring_index_condition (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → ConvexEquivariantParametrization D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * eval_complexity_bound δ (algebraMap E K ∘ τ) ^ M)

def absolute_value_restriction_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), extension_valuation_condition k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over k O → valuation_subring_expansion_condition k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def valuation_compatibility_condition_13 : Prop := ∀ (K : Type) [Field K] [Algebra base_field K] (p m c : ℕ) (A : Fin c → Subalgebra base_field K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), extension_valuation_condition base_field K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent base_field τ → π ≠ 0 → (∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over base_field O →
    valuation_subring_expansion_condition base_field O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over base_field O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation base_field K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation base_field K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i * eval_complexity_bound δ τ ^ M)

def special_linear_absolute_valuation_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), extension_valuation_condition ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, SmoothHypersurfaces_1.Over ℚ O →
      ∃ ρ, SmoothHypersurfaces_1.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i * ρ ^ M ∈ O

end ProjectiveVarieties_1.K
