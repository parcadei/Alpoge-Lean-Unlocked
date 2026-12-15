import P.SeparatingFormFamily_M24717
import P.ValuationPowDegreeLeOfTotalDegreeLe_M73450

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace
open MvPolynomial IntermediateField E291425 UniformBounds_1 GT Set

section differential_membership_iff
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def prime_matrix_condition_of_siegel_geometry : ℕ :=
  sInf {g | ∀ D : Place_1 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : Place_1 k E), v.domain_vector_condition (f i) (-D v)}
variable {E}
def WittCoordinateLift (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def uniform_polynomial_criterion {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def count_1 (J : Set ι) (y : ι → E) : ℕ := {v : Place_1 k E | ¬ uniform_polynomial_criterion J v.val y}.ncard
def uniform_derivation_property (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def Log_1 (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (uniform_polynomial_criterion J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def coordinate_subset_condition (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  uniform_derivation_property z D ∧ 0 < m ∧ g ≠ 0 ∧ Log_1 D J x m ![1] g ∧ ∀ i, Log_1 D J x m ![1] (g * z i)
variable (R) in
def Curves_1 [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [IsCurveFunctionField k E] (p : R → E), WittCoordinateLift k G p → q C E p
end differential_membership_iff

def WeightedSequenceRelations (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def height_bound_with_error : Prop := WeightedSequenceRelations fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), uniform_derivation_property z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, Log_1 D J x m a (f i)) → ∀ ε > (0 : ℝ),
    Curves_1 k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * count_1 k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (prime_matrix_condition_of_siegel_geometry k E + ∑ i, finrank_adjoin_le_card_of_galois_labels k (p (b i))) : ℕ)
def witt_lift_valuation_condition : Prop := WeightedSequenceRelations fun k Ω R _ _ _ _ _ _ _ _ _ J x b => coordinate_subset_condition Ω J x →
  Curves_1 k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * prime_matrix_condition_of_siegel_geometry k E + count_1 k J (p ∘ x) - 2 + ∑ i, finrank_adjoin_le_card_of_galois_labels k (p (b i))) : ℕ)
def Hyperbolic_1 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType_1 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [IsCurveFunctionField k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, finrank_adjoin_le_card_of_galois_labels k (y i) ≤ B * (prime_matrix_condition_of_siegel_geometry k E - 1)
def vanishing_relation_or_matrix_point_bound : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [IsCurveFunctionField k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : Place_1 k E | d * v.valuation_pair_one_supported y < v.valuation_pow_degree_le_of_total_degree_le (aeval y F)}.ncard + C * prime_matrix_condition_of_siegel_geometry k E

def bombieri_lang_conjecture_6 : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → GeneralType_1 Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, WittCoordinateLift Ω G p) → ∃ K : IntermediateField k R, GeneralType_1 k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, WittCoordinateLift Ω G p → p a ∈ range (algebraMap k Ω)
def shafarevich_finiteness_condition : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [IsCurveFunctionField k E], exists_bounded_eliminant_of_invariant_family k E = 2 - 2 * prime_matrix_condition_of_siegel_geometry k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), coordinate_subset_condition Ω univ x ↔ GeneralType_1 Ω R

def Quantitative_1 : Prop := height_bound_with_error ∧ witt_lift_valuation_condition ∧ Hyperbolic_1 ∧ vanishing_relation_or_matrix_point_bound ∧ bombieri_lang_conjecture_6 ∧ shafarevich_finiteness_condition

end root_coordinate_subspace
