module
public import P.FgAdjoinAndIsTranscendenceBasis_M67032
public import P.DerivationMinorTerm_M33750

@[expose] public section

namespace w_arith.V.SchemeSetting_1
def bombieri_lang_bound (h : exists_passing_height_index_test) : ℕ → ℕ :=
  EffectiveForm_1.jump_1 fun g => NumberFieldProjectiveHeights.weierstrass_scale g + degree_bound_of_bombieri_lang_height_condition h g
end w_arith.V.SchemeSetting_1

noncomputable section
namespace w_arith.V.SchemeSetting_1
open NumberField Module MvPolynomial w_arith.V.EffectiveForm_1

structure EtaleCoordinateChart {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def etale_chart_family_condition {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → EtaleCoordinateChart y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def number_field_valuation_hypothesis_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → EtaleCoordinateChart (Y ∘ .inl) n), etale_chart_family_condition A
def bombieri_lang_bound_2 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, Alg_102 g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → EtaleCoordinateChart (Y ∘ .inl) n,
      etale_chart_family_condition A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, Alg_102 (G g) Y ((A j).x i)) ∧ (∀ i, Bounded_1 (G g) ((A j).ρ i)) ∧
        Bounded_1 (G g) (A j).inv
def bombieri_lang_growth_condition_1 (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List Sea_100) (c : List height_data),
  check_height_data (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (Sea_100.monic_of_monic_specializations (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → EtaleCoordinateChart (fun i : Fin a => x i) n, etale_chart_family_condition A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, Quo_100 g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, Bounded_1 g ((A j).ρ i)) ∧
          Bounded_1 g (A j).inv
def bombieri_lang_growth_condition_2 (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List Sea_100), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def differential_expansion_in_chart : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : EtaleCoordinateChart y n), HasTrdeg_1 k K n → subalgebra_dimension_condition n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ localization_at_prime_1 (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ localization_at_prime_1 (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def BigDivisorial_1 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm_1 k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m)
  IndependentRatios_1 k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial_1 k n O → IsRegularOn_1 k n m (O : Set K) (ω i)
def bombieri_lang_growth (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : HomogeneousPrimeIdeal k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.coordinate_field_of_two_families),
    let w := derivation_minor_term V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, Alg_102 g t (w o)) →
      (∀ i, Quo_100 g w (f i)) → BigDivisorial_1 k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.DifferentialGenericPoint x → x b ≠ 0 →
        (Exceptional_1 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def arithmetic_valuation_condition_1 : Prop := finite_subalgebra_cover_of_valuations → number_field_valuation_hypothesis_5
def bombieri_lang_uniform_bound : Prop := bombieri_lang_height_bound_2 → number_field_valuation_hypothesis_5 → exists_passing_height_index_test
def bombieri_lang_exceptional_locus_condition_1 : Prop := bombieri_lang_height_bound_2 → ∀ G G', Lift G G' → bombieri_lang_growth_condition_1 G'
def bombieri_lang_growth_of_lift : Prop := ∀ G G', Lift G G' → bombieri_lang_growth_condition_2 G'
def bombieri_lang_degree_condition : Prop := V.number_field_arithmetic_condition_7 → bombieri_lang_height_bound_2 → ∀ h G G', Lift G G' → (∀ b, degree_bound_of_bombieri_lang_height_condition h b ≤ G b) →
  Pol_100.EquivariantRadialContraction G → Field.absolute_value_condition_37 G → bombieri_lang_growth_condition_2 G → bombieri_lang_growth_condition_1 G → bombieri_lang_bound_2 G'
def bombieri_lang_reduction_condition : Prop := bombieri_lang_conjecture_17 → bombieri_lang_condition_4 → bombieri_lang_conjecture_15 → differential_expansion_in_chart →
  bombieri_lang_conclusion → bombieri_lang_hypothesis_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → bombieri_lang_bound_2 G →
    NumberFieldProjectiveHeights.bombieri_lang_height_condition_5 G → bombieri_lang_growth G'
def bombieri_lang_conjecture_13 : Prop := ∀ G, bombieri_lang_growth G → bombieri_lang_conjecture_6

def bombieri_lang_bound_condition (h : exists_passing_height_index_test) : Prop :=
  Computable (bombieri_lang_bound h) ∧ bombieri_lang_bound_2 (bombieri_lang_bound h) ∧ bombieri_lang_growth (bombieri_lang_bound h)

end w_arith.V.SchemeSetting_1
