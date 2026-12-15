import P.ExistsIntegralAdjointSeparator_M22735
import P.NumberFieldCoordinateConditions_M85346

noncomputable section
namespace w_arith.LevelSeven_1
open w_arith.PolyValuations w_arith.BaseValGeom

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)

def FinitelyIndexedField (t : F) : Prop := place_parameter_condition S.wei_121 t ∧ ∀ g, S.wei_121 (D g * t) ≤ S.wei_121 g * S.wei_121 (D t)
def direction_set_condition_1 (X : Set S.Dir) : Prop := ∃ t, FinitelyIndexedField S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.wei_121 (D g * t) = S.wei_121 g * S.wei_121 (D t) →
  ∀ d, sum_109 (S.w d g) - 1 ≤ sum_109 (S.w d (D g)) ∧ (0 ≤ sum_109 (S.w d g) → 0 ≤ sum_109 (S.w d (D g))) ∧
    (d ∈ X → sum_109 (S.w d g) ≤ sum_109 (S.w d (D g)))
def directional_base_condition (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ sum_109 (S.w d g)
def directional_condition (q : F → F) (valuation_monomial_lt_comparison : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, Place_1 K v ∧ (∃ t, sum_109 (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ valuation_monomial_lt_comparison, sum_109 (S.w d g) = sum_109 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure RootedValuationFamily (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationData 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, QuadraticValuationEstimates ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ directional_base_condition (S x) (q x d) base d ∨
    directional_condition (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), sum_109 ((S e'.1).w e'.2 g) = -sum_109 ((S e.1).w e.2 g) ∧
      eta_100 ((S e'.1).w e'.2 g) = eta_100 ((S e.1).w e.2 g) - len * sum_109 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  eventually_common_zero_condition : ∀ x, Set (S x).Dir
  height : V → ℕ
  empty_set_condition : ∀ x, direction_set_condition_1 (S x) (eventually_common_zero_condition x)
  side : ∀ e e', Edge e e' → e.2 ∈ eventually_common_zero_condition e.1 ∨ (eventually_common_zero_condition e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, Place_1 K v → (∃ g ∈ base, sum_109 (v g) ≠ 0) →
    ∃ x d, valuation_operator_compatibility 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def indexed_field_valuation_comparison : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (RootedValuationFamily D base T)

def regular_derivation_at_two_spec : Prop := ResidueBasisLifts fun p _ _ _ _ D => p = 2 → RegularDerivation D ∧ indexed_field_valuation_comparison D

end w_arith.LevelSeven_1
