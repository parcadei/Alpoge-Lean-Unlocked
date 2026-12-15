import P.HasDerivAtChartAffineLine_M36279

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.weierstrass_arithmetic_condition_11
open CategoryTheory AlgebraicGeometry MvPolynomial NumberFieldEmbeddings_1

def hypersurface_chart_condition {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : PolynomialSchemeCharts (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, point_coordinate_condition M Q e y) ∧
    ∀ e y, point_coordinate_condition M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', point_coordinate_condition M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def FieldPointFunctor : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : PolynomialSchemeCharts (Ideal.span {f})),
  f.IsHomogeneous d₀ → hypersurface_chart_condition M

def PrimitiveElementPresentation : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : PolynomialSchemeCharts (Ideal.span {f})),
  f.IsHomogeneous d₀ → hypersurface_chart_condition M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, point_coordinate_condition M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → point_coordinate_condition M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem directional_valuation_bound_of_top (hP : FieldPointFunctor) (hM : PrimitiveElementPresentation) : weierstrass_arithmetic_condition_11 := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.weierstrass_arithmetic_condition_11
