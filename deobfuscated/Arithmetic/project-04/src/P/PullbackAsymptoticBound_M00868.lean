module
public import P.PlaneModel_M52733

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open NumberField Module Polynomial Corollaries_1.Curves_1

def number_field_polynomial_condition_92 : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → Corollaries_1.Curves_1.IntegralProjectiveFamily G t' y' →
    Nonempty (K ≃ₐ[F] K')

def number_field_polynomial_bound_95 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | AbcStatement_1.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | DegreeLe_1 G n ∧ height_1 G ≤ H}.Finite

def sharp_uniform_mordell_of_polynomial_conditions : Prop := uniform_mordell_count_condition → uniform_northcott_bound → number_field_polynomial_bound_95 → number_field_polynomial_condition_92 → sharp_uniform_mordell_count_1

def pullback_asymptotic_bound : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), IsCurveFunctionField F K → Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → DegreeLe_1 G n → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K ≤ γ

def plane_curve_place_lifting : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), IsCurveFunctionField F K → Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ poi_100 F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def critical_point_count_bound : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → DegreeLe_1 G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def polynomial_root_condition : Prop := sharp_mordell_count_condition_1 → pullback_asymptotic_bound → plane_curve_place_lifting → critical_point_count_bound → uniform_plane_curve_point_bound

end w_arith.tower_pairing_criterion
