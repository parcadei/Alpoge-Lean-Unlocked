module
public import P.Place_M86503
public import P.IntegralZeroSetBounds_M82356

@[expose] public section

noncomputable section
namespace w_arith.arithmetic_scheme_condition_1
open Module Real NumberField Matrix AbcStatement_1
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure WeightedRingFiltration (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  interpolation_bound_of_height : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace WeightedRingFiltration
variable (g : WeightedRingFiltration K n)
def height_1 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def compact_chart_density_gluing : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def paired_integrals_eq_diagonal : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def Bounded_1 (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.paired_integrals_eq_diagonal ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : WeightedRingFiltration K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : WeightedRingFiltration K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def intermediate_field_growth_bound (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : WeightedRingFiltration K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.Bounded_1 κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.height_1 (x a) ≤ b
end WeightedRingFiltration

def exists_small_height_filtration_vector : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : WeightedRingFiltration K n),
  ∃ x ≠ 0, g.height_1 x ≤ g.compact_chart_density_gluing / n + g.paired_integrals_eq_diagonal + log |(discr K : ℝ)| + 2
def intermediate_field_condition_8 : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : WeightedRingFiltration K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.compact_chart_density_gluing = g.compact_chart_density_gluing ∧
    (∀ x, x ≠ 0 → g'.height_1 (ι ∘ x) = g.height_1 x) ∧
    ∀ κ, g.Bounded_1 κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.Bounded_1 κ
def field_descent_condition : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : WeightedRingFiltration K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.height_1 (c • x) = g.height_1 x) ∧
  (∀ κ x, g.Bounded_1 κ → x ≠ 0 → |g.height_1 x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.compact_chart_density_gluing ≤ ∑ a, g.height_1 (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.compact_chart_density_gluing = -g.compact_chart_density_gluing ∧ ∀ κ, g.Bounded_1 κ → g'.Bounded_1 κ
def number_field_extension_condition_124 : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : WeightedRingFiltration K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.Bounded_1 κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : WeightedRingFiltration K n, e.Bounded_1 (C * κ) ∧ e.compact_chart_density_gluing = g.compact_chart_density_gluing + g'.height_1 l ∧
      ∀ T κ' b, κ ≤ κ' → e.intermediate_field_growth_bound 1 T κ' b → g.intermediate_field_growth_bound 1 T (C * κ') (b + C)
def field_degree_condition_2 (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : WeightedRingFiltration K n), finrank ℚ K ≤ d → g.Bounded_1 (C * J) →
    g.intermediate_field_growth_bound 1 T (C' * J) (g.compact_chart_density_gluing / n + δ * J)
def intermediate_field_degree_condition_7 : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : WeightedRingFiltration K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.Bounded_1 κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : WeightedRingFiltration K n, e.Bounded_1 (C * κ) ∧ e.compact_chart_density_gluing = g.compact_chart_density_gluing - ∑ a, g.height_1 (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.intermediate_field_growth_bound 1 T κ' b → g.intermediate_field_growth_bound n T κ' (∑ a, g.height_1 (x a) + b + C)
def uniform_growth_of_bounded_filtrations : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : WeightedRingFiltration K n), finrank ℚ K ≤ d → g.Bounded_1 (C * J) →
    g.intermediate_field_growth_bound n T (C' * J) (g.compact_chart_density_gluing + δ * J)
def adelic_matrix_height {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def number_field_generator_condition_3 : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    adelic_matrix_height y (Fin.append (Fin.append P Q) R) + adelic_matrix_height y P ≤
      adelic_matrix_height y (Fin.append P Q) + adelic_matrix_height y (Fin.append P R) + C

def intermediate_field_condition_15 : Prop := exists_small_height_filtration_vector → intermediate_field_condition_8 → field_descent_condition → erdos_szemeredi_conjecture_1.number_ring_ideal_factorization_condition → field_degree_condition_2 2
def field_degree_condition_of_degree_two : Prop := intermediate_field_condition_8 → field_descent_condition → number_field_extension_condition_124 → field_degree_condition_2 2 → ∀ n, 0 < n → field_degree_condition_2 n
def intermediate_field_degree_bound_6 : Prop := intermediate_field_condition_8 → field_descent_condition → intermediate_field_degree_condition_7 → (∀ n, 0 < n → field_degree_condition_2 n) → uniform_growth_of_bounded_filtrations
def valuation_transfer_compatible : Prop := intermediate_field_condition_8 → field_descent_condition → uniform_growth_of_bounded_filtrations → number_field_generator_condition_3 → LieWeightReduction

end w_arith.arithmetic_scheme_condition_1
