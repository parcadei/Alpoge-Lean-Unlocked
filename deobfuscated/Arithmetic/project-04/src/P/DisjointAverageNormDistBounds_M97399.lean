import P.InvariantSiegelFamily_M72022
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
open IntermediateField Filter ValuedFieldExtensions_6 Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure DifferentialGeneratingSystem (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def exists_section_derivative_matrix (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def preimage_of_embedding (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure CartierOperatorData (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def derivation_bound_principle (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → DifferentialGeneratingSystem z D → P p k L σ z D
def cartier_operator_data_existence : Prop := derivation_bound_principle fun p _ _ _ _ _ _ _ _ z _ => ∃ C, CartierOperatorData p z C
def bounded_splitting_with_affine_relations : Prop := derivation_bound_principle fun p _ _ _ _ _ _ _ _ z D => ∀ C h, CartierOperatorData p z C → exists_section_derivative_matrix D h ≠ 0 → ∃ C', CartierOperatorData p h C' ∧ ∀ g, C (g * exists_section_derivative_matrix D h) = C' g * exists_section_derivative_matrix D h
def iterate_continuity_condition : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → CartierOperatorData p z C → CartierOperatorData p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, preimage_of_embedding α (C' g) = C (preimage_of_embedding α g)

structure NormalizedWeightCoordinates where (q κ M δ c d D : ℕ)
structure HeightGrowthBounds (ν : NormalizedWeightCoordinates) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace HeightGrowthBounds
variable {ν : NormalizedWeightCoordinates} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : HeightGrowthBounds ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def extension_submodule_1 : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure AffineRelationSystem (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, DifferentialGeneratingSystem (k := k) S.t D) ∧ (∃ D, DifferentialGeneratingSystem (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, DifferentialGeneratingSystem (k := k) S.z D ∧ exists_section_derivative_matrix D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = preimage_of_embedding (S.φ : R →+* R) (g / exists_section_derivative_matrix D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  cont_diff_and_polynomial_of_linear_generators : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.extension_submodule_1 ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.extension_submodule_1 * S.V ^ ν.c
structure Full_1 (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  trace_span_of_paired_scalars : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end HeightGrowthBounds
def universal_height_condition (ν : NormalizedWeightCoordinates) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], HeightGrowthBounds ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : HeightGrowthBounds ν Ω Y R), S.AffineRelationSystem k → P S
def complex_family_condition : Prop := ∀ ν, universal_height_condition ν ℚ fun S => ∃ a n e, S.Full_1 a n e ∧ S.Full_1 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def cartier_image_condition {ν : NormalizedWeightCoordinates} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : HeightGrowthBounds ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, CartierOperatorData p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def theta_valuation_condition : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  universal_height_condition ν k fun S => S.Full_1 a n e → cartier_image_condition S p a n
def polynomial_atlas_analytic_regularity : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], universal_height_condition ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  cartier_image_condition S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, CartierOperatorData p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def RationalSymplecticTransport : Type := IsLocalRing.ResidueField W
instance : Field (RationalSymplecticTransport W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def derivation_residue_set (a : K) : RationalSymplecticTransport W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def pair_indexed_matrix (α : K →+* K') (β : RationalSymplecticTransport W →+* RationalSymplecticTransport W') : Prop := W'.comap α = W ∧ ∀ a, β (derivation_residue_set W a) = derivation_residue_set W' (α a)
class LocalAutomorphismCompatibility [Algebra K K'] where
  β : RationalSymplecticTransport W →+* RationalSymplecticTransport W'
  bounded_rename_monomial_mul_var : pair_indexed_matrix W W' (algebraMap K K') β
instance [Algebra K K'] [o : LocalAutomorphismCompatibility W W'] : Algebra (RationalSymplecticTransport W) (RationalSymplecticTransport W') := o.β.toAlgebra
def disjoint_average_norm_dist_bounds [Algebra K K'] [LocalAutomorphismCompatibility W W'] (U : Submodule K K') : Submodule (RationalSymplecticTransport W) (RationalSymplecticTransport W') := span _ (derivation_residue_set W' '' U)
variable (K) in
class BoundedProductRing : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def InseparableResidueComparison : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev CompatibleLieCongruences := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure CompatibleValuationFamily (W : CompatibleLieCongruences) : Prop where
  exists_galois_equivariant_injection : ∀ᶠ p in InseparableResidueComparison, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [BoundedProductRing K] (a : K), ∀ᶠ p in InseparableResidueComparison, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [BoundedProductRing K] [BoundedProductRing K'] (α : K →+* K'), ∀ᶠ p in InseparableResidueComparison, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [BoundedProductRing K] [BoundedProductRing K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], LinearIndependent (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) ∘ g)
  exists_bounded_specializations : ∀ (K ι : Type) [Field K] [BoundedProductRing K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W ℚ p) (W K p)], AlgebraicIndependent (RationalSymplecticTransport (W ℚ p)) (derivation_residue_set (W K p) ∘ z)
def uniform_valuative_condition : Prop := ∃ W, CompatibleValuationFamily W
def holds_in_bounded_towers (P : ∀ (_ : CompatibleLieCongruences) (K K' : Type) [Field K] [Field K'] [BoundedProductRing K] [BoundedProductRing K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, CompatibleValuationFamily W → ∀ (K K' : Type) [Field K] [Field K'] [BoundedProductRing K] [BoundedProductRing K'] [Algebra K K'], P W K K'
def prime_power_window_extension_condition : Prop := holds_in_bounded_towers fun W K K' _ _ _ _ _ => (∀ᶠ p in InseparableResidueComparison, Nonempty (LocalAutomorphismCompatibility (W K p) (W K' p)) ∧ CharP (RationalSymplecticTransport (W K p)) p ∧ PerfectField (RationalSymplecticTransport (W ℚ p))) ∧
  (∀ p [LocalAutomorphismCompatibility (W K p) (W K' p)] U a, a ∈ disjoint_average_norm_dist_bounds (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ derivation_residue_set _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (span K s) = span _ (derivation_residue_set _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (U * U') = disjoint_average_norm_dist_bounds _ _ U * disjoint_average_norm_dist_bounds _ _ U' ∧
    disjoint_average_norm_dist_bounds (W K p) (W K' p) (U ⊔ U') = disjoint_average_norm_dist_bounds _ _ U ⊔ disjoint_average_norm_dist_bounds _ _ U' ∧ (disjoint_average_norm_dist_bounds (W K p) (W K' p) U ≤ disjoint_average_norm_dist_bounds _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in InseparableResidueComparison, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (derivation_residue_set (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ derivation_residue_set (W K' p) g' = derivation_residue_set _ g)
def valuation_lifting_condition_15 : Prop := holds_in_bounded_towers fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)],
    Module.finrank (RationalSymplecticTransport (W K p)) (RationalSymplecticTransport (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (RationalSymplecticTransport (W K p)) _ (derivation_residue_set (W K' p) a) = derivation_residue_set _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, DifferentialGeneratingSystem (k := ℚ) z D → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W ℚ p) (W K p)],
    ∃ D', DifferentialGeneratingSystem (k := RationalSymplecticTransport (W ℚ p)) (derivation_residue_set (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (derivation_residue_set _ a) = derivation_residue_set _ (D i a)
def local_coordinate_bound_of_large_subset : Prop := ∀ W, CompatibleValuationFamily W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [BoundedProductRing Ω] [BoundedProductRing Y] [BoundedProductRing R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : HeightGrowthBounds ν Ω Y R), S.AffineRelationSystem ℚ → S.Full_1 a n e → ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Ω p) (W Y p)] [LocalAutomorphismCompatibility (W Y p) (W R p)]
    [LocalAutomorphismCompatibility (W ℚ p) (W Ω p)] [LocalAutomorphismCompatibility (W ℚ p) (W Y p)] [LocalAutomorphismCompatibility (W ℚ p) (W R p)], ∃ S' : HeightGrowthBounds ν (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W Y p)) (RationalSymplecticTransport (W R p)),
      S'.AffineRelationSystem (RationalSymplecticTransport (W ℚ p)) ∧ S'.Full_1 a n e ∧ S'.t = derivation_residue_set _ ∘ S.t ∧ S'.y = derivation_residue_set _ ∘ S.y ∧ S'.x = derivation_residue_set _ ∘ S.x ∧ S'.E n a = disjoint_average_norm_dist_bounds _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [BoundedProductRing L] [Fintype σ] [DecidableEq σ]
def Num_100 (W : CompatibleLieCongruences) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W ℚ p) (W L p)] C, CartierOperatorData p (derivation_residue_set (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ disjoint_average_norm_dist_bounds (W ℚ p) (W L p) G ^ j * disjoint_average_norm_dist_bounds _ _ (H r), C g ∈ derivation_residue_set (W L p) '' U
def Isr_100 {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def bounded_product_principle (P : ∀ {L σ : Type} [Field L] [BoundedProductRing L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, CompatibleValuationFamily W → ∀ (L σ : Type) [Field L] [BoundedProductRing L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  DifferentialGeneratingSystem (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (Num_100 W z s G I H)
def period_tuple_condition : Prop := bounded_product_principle fun {L _ _ _ _ _} _ _ _ _ _ PairedRepresentationBounds => ∃ M : Submodule ℚ L, M.FG ∧ PairedRepresentationBounds M
def prime_field_principle : Prop := bounded_product_principle fun {L _ _ _ _ _} z s G I H PairedRepresentationBounds => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → PairedRepresentationBounds M → DifferentialGeneratingSystem (k := ℚ) u D → Isr_100 O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * exists_section_derivative_matrix D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * exists_section_derivative_matrix D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, PairedRepresentationBounds M'
def polynomial_degree_condition_11 : Prop := bounded_product_principle fun {L _ _ _ _ _} _ _ _ _ _ PairedRepresentationBounds => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [BoundedProductRing Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → PairedRepresentationBounds M → PairedRepresentationBounds U → PairedRepresentationBounds (M ∩ U)
def projection_growth_bound : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, DifferentialGeneratingSystem (k := ℚ) u D → Isr_100 O u i →
  O.valuation (exists_section_derivative_matrix D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (exists_section_derivative_matrix D z * u i) < 1)
def valuation_controlled_spanning_set : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [BoundedProductRing Ω] [BoundedProductRing Y] [BoundedProductRing R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : HeightGrowthBounds ν Ω Y R), S.AffineRelationSystem ℚ → S.Full_1 a n e → ∀ (L : Type) [Field L] [BoundedProductRing L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, DifferentialGeneratingSystem (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → sup_coordinate_valuation O S.x ^ s ≤ sup_coordinate_valuation O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, DifferentialGeneratingSystem (k := ℚ) u D → Isr_100 O u i →
    O.valuation (g * exists_section_derivative_matrix D (S.Z ι) * u i) ^ s < max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, sup_coordinate_valuation O (ι j ∘ X) ^ a
def valuation_subextension_condition : Prop := cartier_operator_data_existence → theta_valuation_condition → polynomial_atlas_analytic_regularity → uniform_valuative_condition → prime_power_window_extension_condition → valuation_lifting_condition_15 → local_coordinate_bound_of_large_subset → period_tuple_condition → prime_field_principle → polynomial_degree_condition_11 → projection_growth_bound → valuation_controlled_spanning_set
def valuation_tower_condition_2 : Prop := complex_family_condition → valuation_controlled_spanning_set → affine_relation_valuation_condition

end
end ValuedFieldExtensions_3.DifferentialGeneratingSystem
