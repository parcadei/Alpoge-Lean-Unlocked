import P.NumberFieldExtensionProperty_M47479
import P.PadicRowComparison_M17601

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open CategoryTheory AlgebraicGeometry NumberField Neron_1 Dual int_106 PairedCoreHypotheses is_dependent_over_set MvPolynomial NumberFieldEmbeddings_1

def point_coordinate_condition {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : PolynomialSchemeCharts I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.exists_chart_for_parameter_fiber k ∧ (∀ o, α (M.exists_nonzero_integer_specialization k (C o)) = e o) ∧ ∀ i, y i = u * α (M.exists_nonzero_integer_specialization k (X i))

def has_100 {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def weierstrass_height_condition_26 : Prop := ∀ (K : Equ_100) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : Abe_100 K) (c : SmoothCoordinateFrame A.X (Fin 3)) (θ : PairedCoreHypotheses.TranslatedThresholdFamily A ≃+ (W.baseChange Alg_100).toProjective.Point), PairedCoreHypotheses.dim A = 1 ∧
    PadicRowComparison A c W.polynomial ∧ ∀ P, ∃ y, c.EtaleSolution P.derivation_compatibility_of_realizations y ∧ (θ P).point = ⟦y⟧

def smooth_weierstrass_model_of_unit_discriminant : Prop := ∀ (K : Equ_100) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : Abe_100 K)
  (c : SmoothCoordinateFrame A.X (Fin 3)), IsUnit W.Δ → PadicRowComparison A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : PolynomialSchemeCharts (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : WittCoordinateLift A e) y, c.EtaleSolution P.derivation_compatibility_of_realizations y →
        point_coordinate_condition M (P.derivation_compatibility_of_realizations ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def weierstrass_model_condition_11 : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (has_100 (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def finite_geometric_torsion : Prop := weierstrass_model_condition_11 → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (has_100 a).Point | n • P = 0}.Finite

def weierstrass_arithmetic_condition_11 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : PolynomialSchemeCharts (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, point_coordinate_condition M Q e y) ∧
    ∀ e y, point_coordinate_condition M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', point_coordinate_condition M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, point_coordinate_condition M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → point_coordinate_condition M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def abelian_variety_condition {K : Type} [Field K] (A : AbelianVariety_1 K) : Prop :=
  ∃ 𝒩 : SmoothSeparatedModel A (𝓞 K), smooth_model_condition_1 𝒩

def weierstrass_model_condition_3 : Prop := weierstrass_height_condition_26 → smooth_weierstrass_model_of_unit_discriminant → weierstrass_model_condition_11 → finite_geometric_torsion → weierstrass_arithmetic_condition_11 →
  ∃ (K : Equ_100) (_ : NumberField K) (A : AbelianVariety_1 K), A.dim = 1 ∧ abelian_variety_condition A

def weierstrass_height_condition_6 : Prop :=
  (∃ (K : Equ_100) (_ : NumberField K) (A : AbelianVariety_1 K), A.dim = 1 ∧ abelian_variety_condition A) → number_field_extension_property_7

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
