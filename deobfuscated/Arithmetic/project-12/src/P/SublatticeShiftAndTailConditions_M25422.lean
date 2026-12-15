module

public import P.CompactChartDensityGluing_M21712

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

structure OrderedShiftAction (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  directional_difference_le_succ : ∀ ϑ, Monotone (sh ϑ)
  homogeneous_circuit_transfer : ∀ ϑ h_loc_19482 l, sh h_loc_19482 (sh ϑ l) ≤ sh (ϑ + h_loc_19482) l ∧ sh (ϑ + h_loc_19482) l ≤ sh h_loc_19482 (sh ϑ l)
  eq_zero_of_disjoint_supports : ∀ l, sh 0 l ≤ l
  le_directional_difference : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  rank_eq_zero_of_is_empty : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  rank_from_cols_identity : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  rank_shift_eq : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  rank_block_diagonal_1 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  rank_mul_le_of_support : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  rank_mul_le_1 : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  add_rank_le_block_triangular : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  weighted_witness_tendsto_zero : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def CommensurableSublatticeFamily.sublattice_at_level {R : Type} [CommRing R] (N : CommensurableSublatticeFamily.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toint_102.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).1
structure CommensurableSublatticeFamily.SublatticeShiftAndTailConditions {R : Type} [CommRing R] (N : CommensurableSublatticeFamily.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.sublattice_at_level (-φ) ι) + N.rel (N.sublattice_at_level φ ι) A) atTop (𝓝 0)

structure CommensurableSublatticeFamily.OrderedFamilyIso {R : Type} [CommRing R] (N N' : CommensurableSublatticeFamily.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ = ⟨_, N'.mem_valuation_subring_of_is_integral_2 ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), matrix_row_condition t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  subspace_correspondence_inf_matrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_matrix_preimage t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.exi_108 t
  sum_index_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.sum_index_mem A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.sum_index_submodule (e κ B).1

namespace OrderedShiftAction
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

structure FilteredMatrixRank where
  N : CompleteStrictRank.{0} ℤ
  U : T → N.toint_102.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure BoundedLatticeFiltration where
  N : CommensurableSublatticeFamily.{0} ℤ
  inertia_action_of_finite_order : N.SublatticeShiftAndTailConditions
  U : T → N.toint_102.Sub Unit
  mono : Monotone U
  shift_origin : ∀ φ, U (τ.sh (-φ) τ.o) = N.sublattice_at_level φ Unit
  gen : N.GeneralPosition_1 fun p : T × ℝ => U p.1 ⊔ N.sublattice_at_level p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.sublattice_at_level (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => U (l i)) ⊔ N.sublattice_at_level φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : Closed_1
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  shift_origin : U τ.o = C.o
  map_shift : ∀ ϑ l, U (τ.sh ϑ l) = C.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (U l)
  gen : C.toCommensurableSublatticeFamily.GeneralPosition_1 fun p : T × ℝ => C.exists_group_factorization p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toCommensurableSublatticeFamily.compact_chart_density_gluing (C.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end OrderedShiftAction

end Ari_102
