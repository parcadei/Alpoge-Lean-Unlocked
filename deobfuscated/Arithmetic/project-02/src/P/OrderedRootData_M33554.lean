import P.AnalyticLocalSection_M38038

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable
open scoped Classical

def siegel_scale_compactness : Prop := ∀ E : ℕ → List Sea_100, (∀ N, ∃ x, ∀ i ≤ N, siegel_scale_estimate (E i) x) → ∃ x, ∀ i, siegel_scale_estimate (E i) x

structure PowerClassTransfer : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, SamePowerClasses x x'
  shadow (E : List Sea_100) (x x' : ℕ → ℂ) : SamePowerClasses x x' → siegel_scale_estimate E x → siegel_scale_estimate E x'
  witness (E : List Sea_100) (x : ℕ → ℂ) : siegel_scale_estimate E x → ∃ y, (∀ c ∈ E, c.val (exists_iterate_close_to_constant x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : SamePowerClasses x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → SamePowerClasses (bound_of_adjoint_spectral_condition t x) (bound_of_adjoint_spectral_condition t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : Sea_100, p.val (bound_of_adjoint_spectral_condition t x) = 0 ∧ ∃ t', p.val (bound_of_adjoint_spectral_condition t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def polynomial_generator_condition : Prop := ∀ (E : List Sea_100) (x : ℕ → ℂ), ¬siegel_scale_estimate E x → ∃ (A : List Sea_100) (d : Sea_100),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬siegel_scale_estimate E x'

def dedekind_ideal_inequality_condition : Prop := ∀ (E : List Sea_100) (x : ℕ → ℂ), siegel_scale_estimate E x → ∃ (A w r : List Sea_100) (d : Sea_100) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (exists_iterate_close_to_constant x' fun i => (r.getD i []).val (bound_of_adjoint_spectral_condition θ x') / d.val x') = 0

def vanishing_relation_or_matrix_point_bound : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), uniform_padic_predicate R →
  uniform_padic_predicate fun a x => ¬R a x

def polynomial_degree_condition : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), uniform_padic_predicate S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def discriminant_error_bound : Prop := ∃ W : ℕ → ℕ, SublatticeShiftAndTailConditions W ∧ ∀ (E : List Sea_100) (x : ℕ → ℂ), ∃ p : Sea_100, encode p ≤ W (encode E) ∧
  (∃ t, p.val (bound_of_adjoint_spectral_condition t x) ≠ 0) ∧ ((∀ t, siegel_scale_estimate E (bound_of_adjoint_spectral_condition t x) → p.val (bound_of_adjoint_spectral_condition t x) = 0) ∨
    ∀ t, ¬siegel_scale_estimate E (bound_of_adjoint_spectral_condition t x) → p.val (bound_of_adjoint_spectral_condition t x) = 0)

structure SearchEncodingBounds : Prop where
  derivation_minor_term (E : List Sea_100) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : Sea_100) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, SublatticeShiftAndTailConditions G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, SublatticeShiftAndTailConditions G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  mab_100 (E : List Sea_100) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) → siegel_scale_estimate E x → siegel_scale_estimate E x'
  primrec_homogeneous_vanishing_bound (V : Type) (c : Sea_100) (v : ℕ → Option V) : primrec_homogeneous_vanishing_bound (c.val fun i => (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure FormulaComplexityBounds (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : bounded_locus_condition (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : primrec_homogeneous_vanishing_bound p ≤ b → bounded_locus_condition (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : bounded_locus_condition b R → bounded_locus_condition (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, bounded_locus_condition b (R j)) →
    bounded_locus_condition (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : bounded_locus_condition b R → bounded_locus_condition (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : bounded_locus_condition b R → (∀ v, e v ≤ b) →
    ∃ E : List Sea_100, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ siegel_scale_estimate E x

def polynomial_subfield_criterion_2 : Prop := ∃ G : ℕ → ℕ, SublatticeShiftAndTailConditions G ∧ FormulaComplexityBounds G

structure PredicateClosureAxioms : Prop where
  pure {Γ : AnalyticLocalSection} (p : Γ.P → Prop) : matrix_abs_value Γ fun π _ => p π
  not {Γ R} : matrix_abs_value Γ R → matrix_abs_value Γ fun π x => ¬R π x
  and {Γ R S} : matrix_abs_value Γ R → matrix_abs_value Γ S → matrix_abs_value Γ fun π x => R π x ∧ S π x
  or {Γ R S} : matrix_abs_value Γ R → matrix_abs_value Γ S → matrix_abs_value Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : matrix_abs_value Γ R → matrix_abs_value Γ S → matrix_abs_value Γ fun π x => R π x → S π x
  iff {Γ R S} : matrix_abs_value Γ R → matrix_abs_value Γ S → matrix_abs_value Γ fun π x => R π x ↔ S π x
  hom_bound {Γ : AnalyticLocalSection} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : subgroup_growth_condition J → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → matrix_abs_value Γ fun π x => ∀ j, R π x j
  exists_block_witness {Γ : AnalyticLocalSection} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : subgroup_growth_condition J → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → matrix_abs_value Γ fun π x => ∃ j, R π x j
  finite_index_bound_eq {Γ : AnalyticLocalSection} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : SublatticeShiftAndTailConditions n → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), SublatticeShiftAndTailConditions j → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → matrix_abs_value Γ fun π x => ∀ j ≤ n π, R π x j
  exists_fin_indexed_witness {Γ : AnalyticLocalSection} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : SublatticeShiftAndTailConditions n → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), SublatticeShiftAndTailConditions j → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → matrix_abs_value Γ fun π x => ∃ j ≤ n π, R π x j
  exists_polynomial_witness_1 {Γ : AnalyticLocalSection} {Y W r h} {R : ∀ π x, Y π x → Prop} : (matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => ∃ a, r π x.1 a x.2) →
    (matrix_abs_value (Γ.ext Y W r h) fun π x => R π x.1 x.2) → matrix_abs_value Γ fun π x => ∃ a, R π x a
  polynomial_criterion_3 {Γ : AnalyticLocalSection} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      matrix_abs_value (Γ.ext Y W r h) fun π x => R π x.1 x.2
  exists_hom_witness {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), parameterized_family_condition Γ' (fun π => W (ρ.par π)) a →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → matrix_abs_value Γ fun π x => ∃ a, R π x a
  polynomial_bound_eq_1 {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), parameterized_family_condition Γ' (fun π => W (ρ.par π)) a →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → matrix_abs_value Γ fun π x => ∀ a, R π x a
  exists_polynomial_witness {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), scalar_family_condition Γ' a →
    matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → matrix_abs_value Γ fun π x => ∃ a, R π x a
  polynomial_bound_eq_2 {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), scalar_family_condition Γ' a →
    matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → matrix_abs_value Γ fun π x => ∀ a, R π x a
  given {Γ : AnalyticLocalSection} {R} {S : ∀ π x, R π x → Prop} : matrix_abs_value Γ R → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), matrix_abs_value Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      matrix_abs_value Γ fun π x => ∃ h, S π x h
  polynomial_bound_eq {Γ : AnalyticLocalSection} {R S : ∀ π, Γ.X π → Prop} : matrix_abs_value Γ R → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → matrix_abs_value Γ' fun π x => S (ρ.par π) (ρ.pt x)) → matrix_abs_value Γ fun π x => R π x ∧ S π x
  var {Γ : AnalyticLocalSection} (W : Γ.P → Type) : parameterized_family_condition (Γ.exists_exponential_counting_parameters W) W fun _ x => x.2
  zero {Γ : AnalyticLocalSection} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (SublatticeShiftAndTailConditions fun π => primrec_homogeneous_vanishing_bound (p π)) →
    matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R π x.1 x.2) → parameterized_family_condition Γ W a → matrix_abs_value Γ fun π x => R π x (a π x)
  sta_101 {P : Type} [Pol_100 P] {V : P → Type} {R} : uniform_complex_relation V R → ∀ π y y', SamePowerClasses y y' → R π y → R π y'

structure AnalyticGraphCriterion : Prop where
  graph {Γ : AnalyticLocalSection} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), scalar_family_condition Γ' a →
    matrix_abs_value Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → scalar_family_condition Γ φ
  eq {Γ φ ψ} : scalar_family_condition Γ φ → scalar_family_condition Γ ψ → matrix_abs_value Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : scalar_family_condition Γ φ → scalar_family_condition Γ ψ → matrix_abs_value Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : scalar_family_condition Γ fun _ _ => 0
  one {Γ} : scalar_family_condition Γ fun _ _ => 1
  nat {Γ : AnalyticLocalSection} {n : Γ.P → ℕ} : SublatticeShiftAndTailConditions n → scalar_family_condition Γ fun π _ => n π
  int {Γ : AnalyticLocalSection} {n : Γ.P → ℤ} : SublatticeShiftAndTailConditions n → scalar_family_condition Γ fun π _ => n π
  add {Γ φ ψ} : scalar_family_condition Γ φ → scalar_family_condition Γ ψ → scalar_family_condition Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : scalar_family_condition Γ φ → scalar_family_condition Γ ψ → scalar_family_condition Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : scalar_family_condition Γ φ → scalar_family_condition Γ fun π x => -φ π x
  mul {Γ φ ψ} : scalar_family_condition Γ φ → scalar_family_condition Γ ψ → scalar_family_condition Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : scalar_family_condition Γ φ → scalar_family_condition Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : scalar_family_condition Γ φ → scalar_family_condition Γ ψ → scalar_family_condition Γ fun π x => φ π x / ψ π x
  pow {Γ : AnalyticLocalSection} {φ} {n : Γ.P → ℕ} : scalar_family_condition Γ φ → SublatticeShiftAndTailConditions n → scalar_family_condition Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : matrix_abs_value Γ R → scalar_family_condition Γ φ → scalar_family_condition Γ ψ →
    scalar_family_condition Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : AnalyticLocalSection} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (SublatticeShiftAndTailConditions fun π => (s π).card) →
    (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → scalar_family_condition Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : AnalyticLocalSection} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (SublatticeShiftAndTailConditions fun π => (s π).card) →
    (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → scalar_family_condition Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : AnalyticLocalSection} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : SublatticeShiftAndTailConditions n →
    (parameterized_family_condition Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → scalar_family_condition Γ fun π x => (M π x).det
  aeval {Γ : AnalyticLocalSection} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (SublatticeShiftAndTailConditions fun π => primrec_homogeneous_vanishing_bound (p π)) → parameterized_family_condition Γ W a →
    scalar_family_condition Γ fun π x => aeval (a π x) (p π)
  elim {Γ : AnalyticLocalSection} {W W' : Γ.P → Type} {a a'} : parameterized_family_condition Γ W a → parameterized_family_condition Γ W' a' →
    parameterized_family_condition Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : AnalyticLocalSection} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : subgroup_growth_condition I → subgroup_growth_condition J →
    (parameterized_family_condition Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → matrix_abs_value Γ fun π x => LinearIndependent ℂ (a π x)

def polynomial_generation_condition_8 : Prop := ∀ (Γ : AnalyticLocalSection) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), scalar_family_condition Γ' a → matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → ∃ c : Γ.P → ℕ, SublatticeShiftAndTailConditions c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def OrderedRootData : Prop := ∀ (P : Type) [Pol_100 P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), subgroup_growth_condition κ →
  uniform_complex_relation V R → ∃ c : P → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, primrec_homogeneous_vanishing_bound p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def polynomial_relation_condition_83 : Prop := GrowthDualityHypotheses → PowerClassTransfer → siegel_scale_compactness
def polynomial_degree_condition_146 : Prop := GrowthDualityHypotheses → PowerClassTransfer
def polynomial_height_condition_25 : Prop := GrowthDualityHypotheses → PowerClassTransfer → siegel_scale_compactness → polynomial_generator_condition
def finite_span_bound_3 : Prop := GrowthDualityHypotheses → PowerClassTransfer → polynomial_generator_condition → dedekind_ideal_inequality_condition
def integrality_reduction : Prop := GrowthDualityHypotheses → siegel_scale_compactness → polynomial_generator_condition → dedekind_ideal_inequality_condition → vanishing_relation_or_matrix_point_bound
def ordered_root_data_reduction : Prop := GrowthDualityHypotheses → siegel_scale_compactness → vanishing_relation_or_matrix_point_bound → polynomial_degree_condition
def search_encoding_bounds_of_absolute_value_bound : Prop := GrowthDualityHypotheses → SearchEncodingBounds
def archimedean_place_condition_1 : Prop := GrowthDualityHypotheses → PowerClassTransfer → SearchEncodingBounds → siegel_scale_compactness → vanishing_relation_or_matrix_point_bound → polynomial_degree_condition → discriminant_error_bound
def intermediate_field_polynomial_condition_46 : Prop := GrowthDualityHypotheses → SearchEncodingBounds → vanishing_relation_or_matrix_point_bound → polynomial_subfield_criterion_2
def polynomial_evaluation_condition_22 : Prop := PowerClassTransfer → SearchEncodingBounds → polynomial_subfield_criterion_2 → PredicateClosureAxioms
def polynomial_extension_condition_17 : Prop := GrowthDualityHypotheses → PredicateClosureAxioms → AnalyticGraphCriterion
def polynomial_elimination_condition_19 : Prop := GrowthDualityHypotheses → SearchEncodingBounds → discriminant_error_bound → polynomial_subfield_criterion_2 → PredicateClosureAxioms → polynomial_generation_condition_8
def polynomial_subfield_condition_2 : Prop := GrowthDualityHypotheses → SearchEncodingBounds → discriminant_error_bound → polynomial_subfield_criterion_2 → PredicateClosureAxioms → AnalyticGraphCriterion → OrderedRootData

end w_arith.EffectiveForm_1
