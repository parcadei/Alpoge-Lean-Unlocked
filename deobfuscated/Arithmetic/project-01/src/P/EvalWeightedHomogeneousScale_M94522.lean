import P.PolynomialHeightBound_M83515

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.One (lead row_100)
open AbcStatement_1 (ht)
open Fintype (card)

structure NumberFieldBoundParameters (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → ValuativeRankOneBounds (Fin s ⊕ Fin r)

structure OrderedIndexShapes (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → ValuativeRankOneBounds (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : ValuativeRankOneBounds (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace NumberFieldBoundParameters
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r)

def eval_weighted_homogeneous_scale : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def absolute_value_constant : ℝ := Real.log d.eval_weighted_homogeneous_scale

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.absolute_value_constant⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.absolute_value_constant⌉₊

def local_derivation_defect (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    local_derivation_defect (j + 1) + (2 * local_derivation_defect (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def lower_place_index (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def upper_place_index (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def exists_joint_modular_model (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.local_derivation_defect j + 3) * d.lower_place_index j -
      d.T * d.lower_place_index j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.local_derivation_defect j * d.upper_place_index j -
      d.local_derivation_defect (j - 1) * d.upper_place_index j

end NumberFieldBoundParameters

namespace NumberFieldBoundParameters
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r) {φ : Type}

def valuation_comparison_of_linear_forms (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def bool_scalar (b : Bool) : F := if b then ((d.eval_weighted_homogeneous_scale : ℕ) : F)⁻¹ else 1

def indexed_valuation_matrix (ch : OrderedIndexShapes s r φ) (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  valuative_matrix κ (d.u κ.real) * d.valuation_comparison_of_linear_forms (ch.π j) j *
    Matrix.diagonal fun k => d.bool_scalar κ.real ^ d.size j k
end NumberFieldBoundParameters

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def matrix_factorization_condition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def valuation_cover_of_finite_data (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => matrix_factorization_condition M τ p.1 p.2 else (M, 1)

def matrix_row_equiv {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace NumberFieldBoundParameters
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r) {φ : Type}

def chart_matrix_pair (ch : OrderedIndexShapes s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  valuation_cover_of_finite_data (d.indexed_valuation_matrix ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def exists_bounded_multiplicities (ch : OrderedIndexShapes s r φ) : SplitIndexSystem s r φ :=
  ⟨d.first, ch.π, d.size, d.local_derivation_defect, d.exists_joint_modular_model, ch.shape, ch.l₁⟩

def specialization_at_marked_point (ch : OrderedIndexShapes s r φ) (e : ℕ) : WeightedLevelRepresentation s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.bool_scalar
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.chart_matrix_pair ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.chart_matrix_pair ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.chart_matrix_pair ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.chart_matrix_pair ch f j).2 i i) ^
          (d.T - 2 * d.local_derivation_defect j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).coordinate_pow_mem_of_homogeneous_system d.D d.W *
          d.bool_scalar (ch.shape f).real ^ d.exists_joint_modular_model j)

def infinite_place_label_1 (ch : OrderedIndexShapes s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infinite_place_bounds_1 w) fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.infinite_place_bounds_1 w) j)

def finite_place_index (ch : OrderedIndexShapes s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.κ₁ w) j)
end NumberFieldBoundParameters
end w_arith.FixedDegree_1
