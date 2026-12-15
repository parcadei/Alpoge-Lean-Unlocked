module

public import P.EtaleSolutionOfCoarsening_M95927
public import P.AlgebraicIndependentOfAdjoinEqTop_M44885

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : FiniteFamilyData B) : Type := D.A ⊕ D.J ⊕ D.J

def faithful_killing_representation (D : FiniteFamilyData B) : Q D → B := Sum.elim D.node (Sum.elim D.indexed_value D.indexed_value)

def optional_coordinate_1 (D : FiniteFamilyData B) : Q D → Option D.C := Sum.elim D.partial_map (Sum.elim (fun j => some (D.index_map_1 j)) fun _ => none)

variable {D : FiniteFamilyData B}

def finite_constraint_condition (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, optional_coordinate_1 D q = some i

def PolynomialTraceRealization (H : Finset D.C) (q : Q D) : Prop := finite_constraint_condition H q ∨ (q.isLeft ∧ D.pt (faithful_killing_representation D q) = true)

theorem not_finite_constraint_empty (q : Q D) : ¬finite_constraint_condition ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem constraint_insert_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    finite_constraint_condition (insert i H) q ↔ optional_coordinate_1 D q = some i ∨ finite_constraint_condition H q := by simp [finite_constraint_condition]

theorem singleton_constraint_iff {i : D.C} {q : Q D} : finite_constraint_condition {i} q ↔ optional_coordinate_1 D q = some i := by simp [finite_constraint_condition]

theorem not_constraint_of_coordinate_not_mem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : optional_coordinate_1 D q = some i) :
    ¬finite_constraint_condition H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include hD

omit [Fintype B] in
theorem indexed_value_eq_output_map (j : D.J) : D.indexed_value j = D.output_map (D.index_map_1 j) := hD.node_eq_of_some _ _ (hD.lookup_eq_some j)

omit [Fintype B] in
theorem optional_coordinate_output_eq {i : D.C} : ∀ {q : Q D}, optional_coordinate_1 D q = some i → faithful_killing_representation D q = D.output_map i
  | .inl a, h => hD.node_eq_of_some a i h
  | .inr (.inl j), h => (indexed_value_eq_output_map hD j).trans (congrArg D.output_map (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem not_trace_of_coord_not_mem {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : optional_coordinate_1 D q = some i) :
    ¬PolynomialTraceRealization H q := by
  rintro (h | ⟨-, h⟩)
  · exact not_constraint_of_coordinate_not_mem hi hq h
  · rw [optional_coordinate_output_eq hD hq, hD.point_eq_false] at h
    exact Bool.false_ne_true h

end good

variable (t : FiniteIndexData_1 D Z W)

abbrev complex_function_condition_2 : Type := (B → t.ArithmeticCompatibility) × (D.J → t.auxiliary_matrix_minor)
abbrev NatBoundIndex : Type := t.ArithmeticCompatibility × t.auxiliary_matrix_minor
abbrev LatticeSpanningWitness : Type := ∀ j, t.Dc j

def bound_index : Q D → complex_function_condition_2 t → NatBoundIndex t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.indexed_value j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → NatBoundIndex t → LatticeSpanningWitness t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def slice_intersection_dimension_bound (a : Prop) (q : Q D) (k x : NatBoundIndex t) (o : LatticeSpanningWitness t) : ℚ := if a then post t q k o else algebraic_independent_of_adjoin_eq_top (x = k)

theorem slice_bound_eq_post {a : Prop} (h : a) (q : Q D) (k x : NatBoundIndex t) (o : LatticeSpanningWitness t) : slice_intersection_dimension_bound t a q k x o = post t q k o :=
  ite_eq_left h

theorem slice_eq_indicator_of_not {a : Prop} (h : ¬a) (q : Q D) (k x : NatBoundIndex t) (o : LatticeSpanningWitness t) : slice_intersection_dimension_bound t a q k x o = algebraic_independent_of_adjoin_eq_top (x = k) :=
  ite_eq_right h

def relation_generator_set (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → NatBoundIndex t) (o : LatticeSpanningWitness t) : ℚ :=
  slice_intersection_dimension_bound t a q (k ι₀) (x ι₀) o * algebraic_independent_of_adjoin_eq_top (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem relation_generator_eq_indicator {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → NatBoundIndex t) (o : LatticeSpanningWitness t) :
    relation_generator_set t a q ι₀ k x o = algebraic_independent_of_adjoin_eq_top (x = k) := by
  rw [relation_generator_set, slice_eq_indicator_of_not t h, ← indicator_and_1]
  refine indicator_congr ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def lattice_test_pairing (V : Type) (H : Finset D.C) : V ⊕ Q D → complex_function_condition_2 t → NatBoundIndex t × LatticeSpanningWitness t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => slice_intersection_dimension_bound t (finite_constraint_condition H q) q (bound_index t q e) x.1 x.2

def eval2_pderiv_sum_smul_map [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → NatBoundIndex t × LatticeSpanningWitness t) → ℚ :=
  power_series_lift_of_generators (fun _ => 1) (lattice_test_pairing t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def transform_function_pair (e : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t)) : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.indexed_value j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.indexed_value j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem transform_pair_involutive (e : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t)) : transform_function_pair t c (transform_function_pair t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [transform_function_pair, h]
  · cases h : c (D.indexed_value j) <;> simp [transform_function_pair, h]
  · by_cases h : c b = some ι <;> simp [transform_function_pair, h]
  · by_cases h : c (D.indexed_value j) = some ι <;> simp [transform_function_pair, h]

theorem transform_function_pair_fst (e : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t)) (q : Q D) :
    bound_index t q (transform_function_pair t c e).1 = (c (faithful_killing_representation D q)).elim (bound_index t q e.1) fun ι => bound_index t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [bound_index, transform_function_pair, faithful_killing_representation, h]
  · cases h : c (D.indexed_value j) <;> simp [bound_index, transform_function_pair, faithful_killing_representation, h]
  · cases h : c (D.indexed_value j) <;> simp [bound_index, transform_function_pair, faithful_killing_representation, h]

theorem bound_index_transform_snd (e : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t)) (q : Q D) (ι : Z₀) :
    bound_index t q ((transform_function_pair t c e).2 ι) = if c (faithful_killing_representation D q) = some ι then bound_index t q e.1 else bound_index t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [bound_index, transform_function_pair, faithful_killing_representation, h]
  · by_cases h : c (D.indexed_value j) = some ι <;> simp [bound_index, transform_function_pair, faithful_killing_representation, h]
  · by_cases h : c (D.indexed_value j) = some ι <;> simp [bound_index, transform_function_pair, faithful_killing_representation, h]

theorem bound_index_update (e : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t)) (q : Q D) {ι : Z₀} (h : c (faithful_killing_representation D q) = some ι) :
    (fun ι' => bound_index t q ((transform_function_pair t c e).2 ι')) =
      Function.update (fun ι' => bound_index t q (e.2 ι')) ι (bound_index t q e.1) := by
  funext ι'
  rw [bound_index_transform_snd, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem bound_index_transform_pair (e : complex_function_condition_2 t × (Z₀ → complex_function_condition_2 t)) (q : Q D) (h : c (faithful_killing_representation D q) = none) :
    (fun ι' => bound_index t q ((transform_function_pair t c e).2 ι')) = fun ι' => bound_index t q (e.2 ι') := by
  funext ι'
  rw [bound_index_transform_snd, h, ite_eq_right (by simp)]

def configuration_decomposition {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → complex_function_condition_2 t)) × complex_function_condition_2 t ≃ complex_function_condition_2 t × G × (Z₀ → complex_function_condition_2 t) where
  toFun h := ((transform_function_pair t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (transform_function_pair t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (transform_function_pair t (c h.2.1) (h.1, h.2.2)).2), (transform_function_pair t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, transform_pair_involutive]
  right_inv h := by simp only [Prod.mk.eta, transform_pair_involutive]

theorem indicator_update_eq_mul (x k : Z₀ → NatBoundIndex t) (ι : Z₀) (y : NatBoundIndex t) :
    algebraic_independent_of_adjoin_eq_top (Function.update x ι y = k) = algebraic_independent_of_adjoin_eq_top (y = k ι) * algebraic_independent_of_adjoin_eq_top (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← indicator_and_1, Function.update_eq_iff]

theorem indicator_update_eq_off_coord (x k : Z₀ → NatBoundIndex t) (ι : Z₀) (y l : NatBoundIndex t) :
    algebraic_independent_of_adjoin_eq_top (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      algebraic_independent_of_adjoin_eq_top (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  indicator_congr (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem indicator_update_factor (x k : Z₀ → NatBoundIndex t) (ι : Z₀) (y l : NatBoundIndex t) :
    algebraic_independent_of_adjoin_eq_top (Function.update x ι y = Function.update k ι l) = algebraic_independent_of_adjoin_eq_top (y = l) * algebraic_independent_of_adjoin_eq_top (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [indicator_update_eq_mul, Function.update_self]
  exact congrArg _ (indicator_congr (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem relation_generator_update (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → NatBoundIndex t) (y l : NatBoundIndex t) (o : LatticeSpanningWitness t) :
    algebraic_independent_of_adjoin_eq_top (x ι = k ι) * relation_generator_set t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      relation_generator_set t a q ι₀ k x o * algebraic_independent_of_adjoin_eq_top (y = l) := by
  rw [relation_generator_set, relation_generator_set, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← indicator_and_1,
    ← indicator_and_1]
  congr 1
  refine indicator_congr ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev FinitelyIndexedTypes : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → complex_function_condition_2 t)

variable (Z₀ W₀) in
abbrev characteristic_locus : Type := (Z₀ × W₀) × (Z₀ → NatBoundIndex t) × LatticeSpanningWitness t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → NatBoundIndex t) (x : characteristic_locus Z₀ W₀ t) : ℚ :=
  algebraic_independent_of_adjoin_eq_top (q.isLeft → x.1.2 = w) * algebraic_independent_of_adjoin_eq_top (hz → x.1.1 = ι₀) * relation_generator_set t a q ι₀ k x.2.1 x.2.2

def local_configuration_factor (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, FinitelyIndexedTypes Z₀ W₀ X X₀ t → transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p → ℚ
  | .inl v, h, x => algebraic_independent_of_adjoin_eq_top (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (faithful_killing_representation D q)) (fun ι => bound_index t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def family_tensor (T : Inv_100 B Z W V X) (l : B → t.ArithmeticCompatibility) : (∀ v, X v) → ℚ :=
  T.differential_family_estimate (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : Inv_100 B Z W V X) (T₀ : Inv_100 B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) : ℚ :=
  algebraic_independent_of_adjoin_eq_top (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    family_tensor t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def configuration_weight (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p) → ℚ :=
  power_series_lift_of_generators (wt t T T₀ s) (local_configuration_factor t (PolynomialTraceRealization H) (finite_constraint_condition H) fun q z => z (faithful_killing_representation D q))

end Ari_102.FiniteConfigurations.FiniteSelections
