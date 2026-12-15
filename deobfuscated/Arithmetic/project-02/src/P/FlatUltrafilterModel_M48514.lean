import P.Frames_M49248
import P.Bounded_M93876

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module
open scoped NNReal

def is_algebraic_of_mem_adjoin_1 {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def real_valuation_condition_2 (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def EquivariantPeriodMap (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, real_valuation_condition_2 F v → (v f : ℝ) ≤ Real.exp (φ v)}

def EffectiveForm_1 : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ EquivariantPeriodMap F φ}

def BaseChangeCompatibility (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def ring_prime_ideal_condition (S : Set M) (d : ℕ) : Prop := ∀ e, BaseChangeCompatibility F S e → e ≤ d

def projective_measure_condition (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, projective_measure_condition F A ∧ is_algebraic_of_mem_adjoin_1 id A = φ}

structure Equ_100 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure GeneralPosition_1 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def finset_weight_condition (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), TrivialPolynomialReduction L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def finrank_adjoin_le_card_of_galois_labels {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def finite_valuation_bound_condition (m : ℕ) (X : Finset M) : Prop := ∀ φ d, BaseChangeCompatibility F (EquivariantPeriodMap F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  BaseChangeCompatibility F (EquivariantPeriodMap F (p • (φ + is_algebraic_of_mem_adjoin_1 id X))) (d * p ^ m)

structure MixedIndexAxioms {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, projective_measure_condition F (A j)) → 0 < I A
  has_100 : ∀ A : Fin r → Finset M, (∀ j, projective_measure_condition F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), finset_weight_condition F η ∧ 0 < γ ∧
    ∀ B, projective_measure_condition F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, projective_measure_condition F A → ∀ n : ℕ, ring_prime_ideal_condition F (EquivariantPeriodMap F (n • is_algebraic_of_mem_adjoin_1 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, projective_measure_condition F A → projective_measure_condition F B → ∀ (n : ℕ) φ d, φ ≤ n • is_algebraic_of_mem_adjoin_1 id A → ring_prime_ideal_condition F (EquivariantPeriodMap F (φ - is_algebraic_of_mem_adjoin_1 id B)) d →
    ring_prime_ideal_condition F (EquivariantPeriodMap F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, projective_measure_condition F A → ∃ c : ℕ, ∀ n : ℕ,
    BaseChangeCompatibility F (EquivariantPeriodMap F ((n + c) • is_algebraic_of_mem_adjoin_1 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def field_range_le_of_ratios_generate {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def field_tower_principle (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C valuation_subring_tuple_condition : Set G)

structure AnalyticFamilyOnDomain : Prop where
  add_residue_representatives : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ valuation_subring_tuple_condition
  zero : 0 ∈ valuation_subring_tuple_condition
  add_mem_1 : ∀ A ∈ valuation_subring_tuple_condition, ∀ B ∈ valuation_subring_tuple_condition, A + B ∈ valuation_subring_tuple_condition

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends AnalyticFamilyOnDomain C valuation_subring_tuple_condition where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ valuation_subring_tuple_condition → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure MonotoneMultiadditive {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ valuation_subring_tuple_condition) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends AnalyticFamilyOnDomain C valuation_subring_tuple_condition where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ valuation_subring_tuple_condition → B' - B ∈ valuation_subring_tuple_condition → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ valuation_subring_tuple_condition → Q - B ∈ valuation_subring_tuple_condition →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure FlatUltrafilterModel (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C valuation_subring_tuple_condition r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ valuation_subring_tuple_condition
  compact_chart_density_gluing : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ valuation_subring_tuple_condition ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ valuation_subring_tuple_condition ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
