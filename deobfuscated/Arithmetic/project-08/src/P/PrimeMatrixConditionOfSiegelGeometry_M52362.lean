module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def joint_arithmetic_bounds : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def prime_matrix_condition_of_siegel_geometry : ℕ := finrank k (joint_arithmetic_bounds k K)

def poi_100 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure IntegralProjectiveFamily (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe_1 (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def height_1 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, AbcStatement_1.ht ((G.coeff i).coeff j)

def sharp_uniform_mordell_bound : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → (poi_100 F K).encard ≤ B

def uniform_mordell_count_condition : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → N < (poi_100 F K).encard →
      ∃ (G : F[X][X]) (t y : K), IntegralProjectiveFamily G t y ∧ DegreeLe_1 G n ∧ height_1 G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def sharp_uniform_mordell_count_1 : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, IsCurveFunctionField F (K i) ∧ prime_matrix_condition_of_siegel_geometry F (K i) = g ∧ N < (poi_100 F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def sharp_mordell_count_condition_1 : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g → (poi_100 F K).encard ≤ B

def uniform_plane_curve_point_bound : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → IntegralProjectiveFamily G t y →
    DegreeLe_1 G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def sharp_uniform_mordell_count : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → IntegralProjectiveFamily (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ prime_matrix_condition_of_siegel_geometry k K = (f.natDegree - 1) / 2

def sharp_uniform_mordell_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + prime_matrix_condition_of_siegel_geometry k K = n * finrank k⟮t⟯ K + 1

open w_arith.V in
def integer_ring_condition : Prop :=
  ((∀ d, admissible_error_bound {d} fun C L => C * (1 + L)) → sharp_uniform_mordell_bound) ∧
  ((admissible_error_bound Set.univ fun C L => C * (1 + L)) → uniform_mordell_count_condition ∧ sharp_uniform_mordell_count_1) ∧
  ((∀ d, admissible_error_bound {d} fun C L => L + C) → sharp_mordell_count_condition_1 ∧ uniform_plane_curve_point_bound)

end Corollaries_1.Curves_1
