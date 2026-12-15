import P.Core_M20675

namespace EffectiveFaltings_4

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic_1 := AlgebraicClosure ℚ

abbrev Ground_1 := IntermediateField ℚ Algebraic_1

structure AbelianVariety_1 (K : Ground_1) extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground_1} {R S : Type} [CommRing R] [CommRing S] {g h m : ℕ}

noncomputable abbrev specMap_1 (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value_1 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety_1

variable (A : AbelianVariety_1 K)

abbrev FieldValuedPoint (i : K →+* R) : Type := Over.mk (specMap_1 i) ⟶ A.X

noncomputable def relative_dimension_eq_one : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def iterated_derivative_bound (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic_1 →+* PadicAlgCl p)
  (s : Algebraic_1 ≃ₐ[K] Algebraic_1) (n : ℕ) (P : A.FieldValuedPoint (algebraMap K Algebraic_1)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap_1 (s : Algebraic_1 →+* Algebraic_1) ≫ P.left = P.left

def cyclic_divisor_local_condition [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop := ∃ G : Grp (Over _), IsProper G.X.hom ∧
  Nonempty (A.toGrp ≅ (Over.pullback (specMap_1 (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def ThetaValueCompatibility (b : ℕ) (δ : 𝓞 K) : Prop := A.relative_dimension_eq_one ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.iterated_derivative_bound w

structure AffineRatioCover (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  tangent_minor_self_eq_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    value_1 P _ (ratio j k) = value_1 P _ (ratio j i) * value_1 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.FieldValuedPoint e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value_1 P.left (domain j) s = p.eval₂ e fun i => value_1 P.left _ (ratio j i)

def AffineRatioCover.affine_ratio_cover_point_coordinates {A : AbelianVariety_1 K} (c : A.AffineRatioCover m) (P : A.FieldValuedPoint (algebraMap K Algebraic_1))
    (y : Fin m → Algebraic_1) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value_1 P.left _ (c.ratio j i)

def BoxCone (o : Fin m → Algebraic_1) (Z : Set (Fin m → Algebraic_1)) : Prop :=
  ∃ c : A.AffineRatioCover m, c.affine_ratio_cover_point_coordinates 1 o ∧ ∀ y, (∃ P, c.affine_ratio_cover_point_coordinates P y) ↔ y ≠ 0 ∧ y ∈ Z

def is_period_lattice (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.relative_dimension_eq_one → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.FieldValuedPoint σ)) (U : _) (t : Fin A.relative_dimension_eq_one → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value_1 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value_1 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety_1

def Siegel_1 (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def period_subgroup_locus (Ω : Siegel_1 g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def period_subgroup_matrix_condition (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel_1 h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω, Q *ᵥ z ∈ Λ

def field_coordinate_relations (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel_1 g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω, k • N *ᵥ z ∈ Λ

noncomputable def theta_constant (Ω : Siegel_1 g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def theta_coordinate_height_bound (Ω : Siegel_1 g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : Ground_1) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), theta_constant Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def polynomial_jet_compatibility (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.iterated_derivative_bound w) → A.is_period_lattice σ Λ → k ≠ 0 → let D := c (A.relative_dimension_eq_one, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : Siegel_1 (8 * A.relative_dimension_eq_one), period_subgroup_matrix_condition Λ Ω ∧ theta_coordinate_height_bound Ω D H) ∧ ∀ Ω, field_coordinate_relations Λ Ω k → theta_coordinate_height_bound Ω D H

def Torsion_1 (t : ℕ → ℕ → ℕ) : Prop := ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K),
  {P : A.FieldValuedPoint (RingHom.id K) | IsOfFinOrder P}.encard ≤ t A.relative_dimension_eq_one (finrank ℚ K)

def Count_1 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : Ground_1) [NumberField K],
  finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → ∃ l : List (AbelianVariety_1 K), l.length ≤ H n ∧
    ∀ A : AbelianVariety_1 K, A.ThetaValueCompatibility (β n) n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev Sea_100 := List Algebraic_1 × List (List (Algebraic_1 × List ℕ))

def CompatiblePolynomialPresentation (x : Sea_100) (A : AbelianVariety_1 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  A.BoxCone x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def bounded_search_condition (L : (Algebraic_1 × Algebraic_1) × ℕ → List Sea_100) (b : ℕ) : Prop := ∀ α (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b →
  δ ≠ 0 → (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety_1 ℚ⟮α⟯, A.ThetaValueCompatibility b δ ∧ CompatiblePolynomialPresentation x A) ∧
    ∀ A : AbelianVariety_1 ℚ⟮α⟯, A.ThetaValueCompatibility b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), CompatiblePolynomialPresentation x A

def algebraic_numbers_coding_condition [Primcodable Algebraic_1] : Prop :=
  (Computable₂ fun a b : Algebraic_1 => a + b) ∧ Computable₂ fun a b : Algebraic_1 => a * b

def effective_ground_condition (K : Ground_1) : Prop := (∃ α, ℚ⟮α⟯ = K) ∧ (∀ w : HeightOneSpectrum (𝓞 K), ∃ (p : ℕ) (_ : Fact p.Prime)
  (e : Algebraic_1 →+* PadicAlgCl p), ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) ∧
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def abelian_variety_height_condition_1 [NumberField K] (A : AbelianVariety_1 K) : Prop := (∀ w, A.cyclic_divisor_local_condition w → A.iterated_derivative_bound w) ∧
  {w | ¬ A.iterated_derivative_bound w}.Finite ∧ (∀ σ, ∃ Λ, A.is_period_lattice σ Λ) ∧
    ∀ (B : AbelianVariety_1 K) m o (Z : Set (Fin m → _)), A.BoxCone o Z → B.BoxCone o Z → Nonempty (A.toGrp ≅ B.toGrp)

def CMFieldProperties_1 : Prop := (∀ (K : Ground_1) [NumberField K], effective_ground_condition K ∧ ∀ A : AbelianVariety_1 K, abelian_variety_height_condition_1 A) ∧
  (∃ _ : Primcodable Algebraic_1, algebraic_numbers_coding_condition) ∧ ∀ g, (∀ Ω : Siegel_1 g, theta_constant Ω ≠ 0) ∧
    (∃ (K : Ground_1) (_ : NumberField K) (A : AbelianVariety_1 K), A.relative_dimension_eq_one = g ∧
      ∃ σ Λ Ω, A.is_period_lattice σ Λ ∧ field_coordinate_relations Λ Ω 1) ∧ ∀ n : ℕ, n ≠ 0 → ∃ (K : Ground_1) (_ : NumberField K)
        (A : AbelianVariety_1 K), A.relative_dimension_eq_one = g ∧ {P : A.FieldValuedPoint (RingHom.id K) | P ^ n = 1}.encard = (n ^ (2 * g) : ℕ)

open NumberFieldPolynomials_2 in
def integer_ring_condition : Prop := CMFieldProperties_1 ∧ (ValuationIntegralityCriterion → (∃ c, polynomial_jet_compatibility c) ∧ (∃ t, Torsion_1 t) ∧ ∀ b, Count_1 fun _ => b) ∧
  (number_field_polynomial_condition_19 → (∃ c, Computable c ∧ polynomial_jet_compatibility c) ∧ (∃ t, Computable₂ t ∧ Torsion_1 t) ∧ Count_1 id) ∧
  ∀ [Primcodable Algebraic_1], algebraic_numbers_coding_condition →
    (ValuationIntegralityCriterion → ∃ L : ℕ → _, Computable₂ L ∧ ∀ b, ∃ c, ∀ E ≥ c, bounded_search_condition (L E) b) ∧
      (number_field_polynomial_condition_19 → ∃ L, Computable L ∧ ∀ b, bounded_search_condition L b)

end EffectiveFaltings_4
