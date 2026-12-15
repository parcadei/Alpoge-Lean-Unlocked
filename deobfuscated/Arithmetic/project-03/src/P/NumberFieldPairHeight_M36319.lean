module
public import P.AbcPolynomialBound_M44426

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def number_field_ideal_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, formHeight_1 ![a * b] ≤ formHeight_1 ![a] + formHeight_1 ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → formHeight_1 ![a ^ i] = |(i : ℝ)| * formHeight_1 ![a]) ∧
    (∀ a b : K, formHeight_1 ![a + b] ≤ formHeight_1 ![a] + formHeight_1 ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → formHeight_1 ![x i / x j] ≤ affineHeight_1 x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight_1 ![a])

def exists_minimal_zero_subsum : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def number_field_pair_height {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := coordinate_height_2 ![1, u, v]

def ideal_bound (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def ternary_field_bound_spec (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        formHeight_1 ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * number_field_pair_height u v + ((k : ℝ) ^ 3 + 1) * affineHeight_1 c +
            ideal_bound A k d * (1 + Real.log |(discr K : ℝ)|)

def number_field_ideal_condition_28 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, uniform_independence_bound A → ternary_field_bound_spec A

end w_arith.Roth_1.Subspace_1
