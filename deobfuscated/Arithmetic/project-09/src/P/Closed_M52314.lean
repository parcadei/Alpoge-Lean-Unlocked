module

public import P.GeneralPosition_M90956

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

structure Closed_1 extends CommensurableSublatticeFamily.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toint_102.Sub ι)
  matrix_card_le : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  matrix_mem_1 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  subspace_correspondence_inf_matrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.exi_108 t ∈ C ι
  matrix_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.sum_index_submodule T ∈ C (ι ⊕ κ)
  exists_uniform_valuation_bound_of_is_algebraic : ℝ → ∀ {ι : Type} [Fintype ι], toint_102.Sub ι → toint_102.Sub ι
  iterate_mem_ratio_closure : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, exists_uniform_valuation_bound_of_is_algebraic t S ∈ C ι
  matrix_family_identity : ∀ t {ι} [Fintype ι] (A : L ι), exists_uniform_valuation_bound_of_is_algebraic t A.1 = (shift (-t) ι A).1
  ackermann_iterate_bound : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, exists_uniform_valuation_bound_of_is_algebraic t S ≤ S
  shift_sup_initial : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, exists_uniform_valuation_bound_of_is_algebraic t S ⊔ exists_uniform_valuation_bound_of_is_algebraic φ (o.pow ι) = exists_uniform_valuation_bound_of_is_algebraic t (S ⊔ exists_uniform_valuation_bound_of_is_algebraic (φ - t) (o.pow ι))
  matrix_mem : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ exists_uniform_valuation_bound_of_is_algebraic φ (o.pow ι) ∈ L ι
  relative_measure_eq_of_le : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ exists_uniform_valuation_bound_of_is_algebraic φ (o.pow ι)) (T ⊔ exists_uniform_valuation_bound_of_is_algebraic φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toint_102.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ exists_uniform_valuation_bound_of_is_algebraic n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ exists_uniform_valuation_bound_of_is_algebraic n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (exists_uniform_valuation_bound_of_is_algebraic (-φ) (o.pow ι)) + rel (exists_uniform_valuation_bound_of_is_algebraic φ (o.pow ι)) A) atTop (𝓝 0)

namespace Closed_1
variable (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toint_102.Sub ι
abbrev X := T.toCommensurableSublatticeFamily.X
def PrincipalPartBasis (S : T.toint_102.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic t S
def exi_111 (S : T.toint_102.Sub ι) : ℝ := (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι))).toReal
def exists_common_coordinate_indexing (S S' : T.toint_102.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def exists_group_factorization (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)
def exists_monic_annihilator_of_commute (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))).toReal
def subspace_family_condition (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def subobject_family_condition (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def subspace_sup (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.subspace_family_condition s S then h.choose else ⊥
open Classical in
def subspace_supremum (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.subobject_family_condition s S then h.choose else ⊥
def exists_nsmul_mem_lattice_span (S : T.Sub ι) : T.Sub ι := T.subspace_supremum (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) S)
def matrix_measure_condition (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  int_102.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) S
def homogeneous_degree_condition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  int_102.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end Closed_1

end Ari_102
