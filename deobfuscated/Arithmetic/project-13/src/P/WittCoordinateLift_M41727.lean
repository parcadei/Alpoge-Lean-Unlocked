module

public import P.TendstoCenteredValueLog_M46990

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101

inductive BoundedLatticePairs (α : Type)
  | atom (a : α)
  | sup (x y : BoundedLatticePairs α)
  | inf (x y : BoundedLatticePairs α)

namespace BoundedLatticePairs
variable {α β γ : Type}
instance : Max (BoundedLatticePairs α) := ⟨sup⟩
instance : Min (BoundedLatticePairs α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : BoundedLatticePairs α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def is_homogeneous_bind_bihomogeneous (f : α → BoundedLatticePairs β) : BoundedLatticePairs α → BoundedLatticePairs β
  | atom a => f a
  | sup x y => sup (x.is_homogeneous_bind_bihomogeneous f) (y.is_homogeneous_bind_bihomogeneous f)
  | inf x y => inf (x.is_homogeneous_bind_bihomogeneous f) (y.is_homogeneous_bind_bihomogeneous f)
def map (f : α → β) (x : BoundedLatticePairs α) : BoundedLatticePairs β := x.is_homogeneous_bind_bihomogeneous fun a => atom (f a)
def box_parametrization_principle (q : α → Prop) : BoundedLatticePairs α → Prop
  | atom a => q a
  | sup x y => x.box_parametrization_principle q ∧ y.box_parametrization_principle q
  | inf x y => x.box_parametrization_principle q ∧ y.box_parametrization_principle q
def fold_lattice_pairs (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) : BoundedLatticePairs α := l.foldr sup x₀
def combine_lattice_pairs (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) : BoundedLatticePairs α := l.foldr inf x₀

section h_arg_51
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_atom_1 (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_sup (x y : BoundedLatticePairs α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_inf (x y : BoundedLatticePairs α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem atom_satisfies_iff (q : α → Prop) (a : α) : (atom a).box_parametrization_principle q ↔ q a := Iff.rfl
@[simp] theorem bind_atom (g : α → BoundedLatticePairs β) (a : α) : (atom a).is_homogeneous_bind_bihomogeneous g = g a := rfl
@[simp] theorem bind_bihomogeneous_sup (g : α → BoundedLatticePairs β) (x y : BoundedLatticePairs α) : (x ⊔ y).is_homogeneous_bind_bihomogeneous g = x.is_homogeneous_bind_bihomogeneous g ⊔ y.is_homogeneous_bind_bihomogeneous g := rfl
@[simp] theorem homogeneous_action_inf (g : α → BoundedLatticePairs β) (x y : BoundedLatticePairs α) : (x ⊓ y).is_homogeneous_bind_bihomogeneous g = x.is_homogeneous_bind_bihomogeneous g ⊓ y.is_homogeneous_bind_bihomogeneous g := rfl
theorem eval_bind_2 (h : β → L) (g : α → BoundedLatticePairs β) (x : BoundedLatticePairs α) : (x.is_homogeneous_bind_bihomogeneous g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem ring_expr_eval_map (h : β → L) (g : α → β) (x : BoundedLatticePairs α) : (x.map g).eval h = x.eval (h ∘ g) := eval_bind_2 h _ x
theorem homogeneous_bind_assoc (g : α → BoundedLatticePairs β) (h : β → BoundedLatticePairs γ) (x : BoundedLatticePairs α) : (x.is_homogeneous_bind_bihomogeneous g).is_homogeneous_bind_bihomogeneous h = x.is_homogeneous_bind_bihomogeneous fun a => (g a).is_homogeneous_bind_bihomogeneous h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem box_parametrization_principle.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : BoundedLatticePairs α} (hx : x.box_parametrization_principle q) : x.box_parametrization_principle q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem box_parametrization_principle.is_homogeneous_bind_bihomogeneous {q : α → Prop} {q' : β → Prop} {g : α → BoundedLatticePairs β} (h : ∀ a, q a → (g a).box_parametrization_principle q') {x : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle q) : (x.is_homogeneous_bind_bihomogeneous g).box_parametrization_principle q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem box_parametrization_principle.eval_mem_of_sup_inf_closed {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : BoundedLatticePairs α}
    (hx : x.box_parametrization_principle fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem box_principle_fold (q : α → Prop) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) : (fold_lattice_pairs x₀ l).box_parametrization_principle q ↔ x₀.box_parametrization_principle q ∧ ∀ x ∈ l, x.box_parametrization_principle q := by
  induction l with
  | nil => simp [fold_lattice_pairs]
  | cons y l ih => simp only [fold_lattice_pairs, List.foldr_cons, box_parametrization_principle, List.forall_mem_cons] at ih ⊢; tauto
theorem box_parametrization_cons_iff (q : α → Prop) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) : (combine_lattice_pairs x₀ l).box_parametrization_principle q ↔ x₀.box_parametrization_principle q ∧ ∀ x ∈ l, x.box_parametrization_principle q := by
  induction l with
  | nil => simp [combine_lattice_pairs]
  | cons y l ih => simp only [combine_lattice_pairs, List.foldr_cons, box_parametrization_principle, List.forall_mem_cons] at ih ⊢; tauto
theorem fold_eval_le_iff {x₀ : BoundedLatticePairs α} {l : List (BoundedLatticePairs α)} {b : L} :
    (fold_lattice_pairs x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [fold_lattice_pairs]
  | cons y l ih => simp only [fold_lattice_pairs, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem le_combined_eval_iff {x₀ : BoundedLatticePairs α} {l : List (BoundedLatticePairs α)} {b : L} :
    b ≤ (combine_lattice_pairs x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [combine_lattice_pairs]
  | cons y l ih => simp only [combine_lattice_pairs, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem bind_bihomogeneous_fold (g : α → BoundedLatticePairs β) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (fold_lattice_pairs x₀ l).is_homogeneous_bind_bihomogeneous g = fold_lattice_pairs (x₀.is_homogeneous_bind_bihomogeneous g) (l.map (is_homogeneous_bind_bihomogeneous g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem bind_combine_lattice_pairs (g : α → BoundedLatticePairs β) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (combine_lattice_pairs x₀ l).is_homogeneous_bind_bihomogeneous g = combine_lattice_pairs (x₀.is_homogeneous_bind_bihomogeneous g) (l.map (is_homogeneous_bind_bihomogeneous g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end h_arg_51
end BoundedLatticePairs

abbrev WittCoordinateLift (A : Type) := Fin 7 → A
abbrev FilteredNilpotentGenerators (n : ℕ) := Option (Fin 6 × Fin n)
def FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain {n : ℕ} : FilteredNilpotentGenerators n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def FilteredNilpotentGenerators.mul_mem_of_compatible_extension {n : ℕ} : FilteredNilpotentGenerators n → ℕ
  | none => 0
  | some q => q.2
abbrev NormalizedWeightCoordinates (n : ℕ) := FilteredNilpotentGenerators n × Bool
abbrev DifferentialHeightData (n : ℕ) := NormalizedWeightCoordinates n × Fin n → ℝ≥0

def exists_fraction_of_adjoin_eq {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : WittCoordinateLift A) (E : NormalizedWeightCoordinates n → M) : NormalizedWeightCoordinates n → M
  | (β, false) => E (β, false) + y β.matrix_evaluations_eq_on_domain • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : FilteredNilpotentGenerators n → ℝ≥0) : DifferentialHeightData n := fun q =>
  if (q.2 : ℕ) = q.1.1.mul_mem_of_compatible_extension then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def o097893 (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : FilteredNilpotentGenerators n => β.matrix_evaluations_eq_on_domain ∈ T).card

structure WeightedResidueData (V : Type) (n : ℕ) where
  y : V
  s : FilteredNilpotentGenerators n → ℝ≥0
  t : FilteredNilpotentGenerators n → ℝ≥0
  β : ℝ
def WeightedResidueData.map {V V' : Type} {n : ℕ} (f : V → V') (x : WeightedResidueData V n) : WeightedResidueData V' n := ⟨f x.y, x.s, x.t, x.β⟩
def WeightedResidueData.AlgebraicCoordinateData {V : Type} {n : ℕ} (x : WeightedResidueData V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def independent_residue_weight {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} (ζ : number_field_zeta_condition.IndependentSum W n)
    (E : NormalizedWeightCoordinates n → number_field_zeta_condition.characteristic_locus → ZMod (p ^ n)) (σ : ℝ) (x : WeightedResidueData (WittCoordinateLift (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (exists_fraction_of_adjoin_eq x.y E) (wt x.s x.t)).step (x.β * σ)

inductive SevenIndexConstraint (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def SevenIndexConstraint.map {V V' : Type} (f : V → V') : SevenIndexConstraint V → SevenIndexConstraint V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def SevenIndexConstraint.AffineRelationSystem {V : Type} : SevenIndexConstraint V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure RationalUltrascale where
  A : ℝ
  ε : ℝ
  cartan_matrix_a_pos_def : 0 < A
  ε_pos : 0 < ε

namespace RationalUltrascale
variable (s : RationalUltrascale) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem period_index_pos : 0 < s.N := div_pos s.ε_pos s.cartan_matrix_a_pos_def
def compact_chart_density_gluing (β : FilteredNilpotentGenerators n) (α : ℝ) : WeightedResidueData V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def mat_100 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : WeightedResidueData V n := ⟨0, 0, fun β => ω β.matrix_evaluations_eq_on_domain, γ * s.N⟩
def mab_100 (z : V) (T : Finset (Fin 7)) (θ : ℝ) : WeightedResidueData V n :=
  ⟨z, fun β => if β.matrix_evaluations_eq_on_domain ∈ T then 1 else 0, 0, o097893 n T * s.A - θ * s.N⟩
def M : BoundedLatticePairs (WeightedResidueData V n) :=
  .combine_lattice_pairs (.atom (compact_chart_density_gluing n none s.A)) ((Finset.univ : Finset (FilteredNilpotentGenerators n)).toList.map fun β =>
    .atom (compact_chart_density_gluing n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def Pol_101 : BoundedLatticePairs (WeightedResidueData V n) :=
  s.M n ⊓ .fold_lattice_pairs (.atom (s.mat_100 n 1 1)) ((Finset.univ : Finset (FilteredNilpotentGenerators n)).toList.map fun β =>
    .atom (compact_chart_density_gluing n β (s.A + s.ε * s.N)))
def S : SevenIndexConstraint V → BoundedLatticePairs (WeightedResidueData V n)
  | .t z T θ => (s.M n ⊓ .atom (s.mab_100 n z T θ)) ⊔ s.Pol_101 n
  | .c ω γ => (s.M n ⊓ .atom (s.mat_100 n ω γ)) ⊔ s.Pol_101 n
end RationalUltrascale

end Ari_102.Pri_101
