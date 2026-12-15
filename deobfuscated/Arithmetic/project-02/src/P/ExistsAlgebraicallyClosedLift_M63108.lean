module
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.subfield_comparison
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem homogeneous_sum_elim {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) (hσ : Homogeneous_1 σ) :
    Homogeneous_1 (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def exists_algebraically_closed_lift (ω : HomogeneousCoefficientSystem ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : HomogeneousCoefficientSystem (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  split_coordinate_poly L _ _ x hx := ω.split_coordinate_poly L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem chart_condition_descends {ω : HomogeneousCoefficientSystem ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (exists_algebraically_closed_lift ω σ).projective_chart_condition_1 o x) : ω.projective_chart_condition_1 o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem integral_subset_monomials_lift {ω : HomogeneousCoefficientSystem ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.IntegralSubsetMonomials) :
    (exists_algebraically_closed_lift ω σ).IntegralSubsetMonomials :=
  fun L _ _ o x hx D hD => h L o x (chart_condition_descends hx) D hD

theorem closed_pullback_1 {ω : HomogeneousCoefficientSystem ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.Closed_1) :
    (exists_algebraically_closed_lift ω σ).Closed_1 :=
  fun L _ _ o x hx a D D' => h L o x (chart_condition_descends hx) a D D'

theorem homogeneous_family_size_bound_1 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : HomogeneousCoefficientSystem ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : effective_coset_condition_1 g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, Sized_1 g θ (σ i)) :
    effective_coset_condition_1 g θ (Sum.elim ρ σ) (exists_algebraically_closed_lift ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, abv_100, ?_, h_loc_9582⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end Corollaries_1.LogCotangent_1.subfield_comparison
