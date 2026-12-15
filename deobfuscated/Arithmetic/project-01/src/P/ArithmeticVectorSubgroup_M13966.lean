import P.ModularScaleParameters_M94511
import P.QuotientChartHomApply_M26817

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.AllDegreesForm_1 (logarithmic_field_height)
open w_arith.Roth_1.Subspace_1 (quotient_chart_hom)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def initial_matrix_columns (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def finite_place_matrix_condition_2 (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ finite_place_lattice M Φ ∧ ∀ a ∈ finite_place_lattice M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      matrix_vector_height M (Pi.single k 1) ≤ matrix_vector_height M a

def archimedean_matrix_height (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)

def mixed_index_place : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

variable (F n) in
def arithmetic_vector_subgroup : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  add_mem' ha hb k := (ha k).add (hb k)
  zero_mem' _ := isIntegral_zero
  neg_mem' ha k := (ha k).neg

def finite_place_constraint_set (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs

def is_archimedean_place : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = finite_place_lattice M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = finite_place_constraint_set M Φ T

def local_absolute_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∀ C, matrix_compatibility_1 V Φ C →
  ∀ j : Fin (s + 1), ModularScaleParameters (initial_matrix_columns V C j) Φ S ∧ finite_place_matrix_condition_2 (initial_matrix_columns V C j) Φ ∧
    ∀ k : Fin j, matrix_vector_height (initial_matrix_columns V C j) (Pi.single k 1) =
      matrix_vector_height V (fun i => C i (Fin.castLE j.is_le k))

def number_field_absolute_value_condition_24 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters M Φ S → finite_place_matrix_condition_2 M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (matrix_vector_height M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F)

def exists_nonsingular_row_minor : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0

def maximal_minor_row_expansion : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k

def place_bound_of_coordinate_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixed_index_place p = w → |(Ψ *ᵥ quotient_chart_hom F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def absolute_value_estimate_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ archimedean_matrix_height G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = quotient_chart_hom F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def absolute_value_comparison_condition_14 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters M Φ S → (∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ finite_place_lattice M Φ, y = quotient_chart_hom F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def covolume_index_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → arithmetic_vector_subgroup F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = quotient_chart_hom F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((arithmetic_vector_subgroup F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n

def exp_neg_le_subgroup_index_of_minor_bounds : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = finite_place_constraint_set M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G).index

def lattice_index_product_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = finite_place_constraint_set M Φ T → (G₂ : Set (Fin n → F)) = finite_place_constraint_set M Φ {w} →
  (G₃ : Set (Fin n → F)) = finite_place_constraint_set M Φ (insert w T) →
  ((arithmetic_vector_subgroup F n).addSubgroupOf G₃).index ≠ 0 →
  ((arithmetic_vector_subgroup F n).addSubgroupOf G₁).index * ((arithmetic_vector_subgroup F n).addSubgroupOf G₂).index ≤
    ((arithmetic_vector_subgroup F n).addSubgroupOf G₃).index

def lattice_index_finite : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  ModularScaleParameters M Φ S → (∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) →
  (G : Set (Fin n → F)) = finite_place_lattice M Φ → (G' : Set (Fin n → F)) = finite_place_constraint_set M Φ T →
  arithmetic_vector_subgroup F n ≤ G' ∧ G' ≤ G ∧ ((arithmetic_vector_subgroup F n).addSubgroupOf G).index ≠ 0

def absolute_value_product_condition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * logarithmic_field_height F)

def integral_basis_of_absolute_bounds : Prop := local_absolute_bound → number_field_absolute_value_condition_24 → has_integral_basis_1
def linear_independence_reduction_1 : Prop := archimedean_matrix_bound → exists_nonsingular_row_minor → maximal_minor_row_expansion → absolute_value_estimate_condition →
  absolute_value_comparison_condition_14 → absolute_value_product_condition_6 → number_field_absolute_value_condition_24
def lattice_embedding_estimate : Prop := place_bound_of_coordinate_bounds → absolute_value_estimate_condition
def integral_matrix_reduction_1 : Prop := uniform_denominator → is_archimedean_place →
  lattice_index_finite → exp_neg_le_subgroup_index_of_minor_bounds → lattice_index_product_bound → covolume_index_bound →
  absolute_value_comparison_condition_14

end w_arith.FixedDegree_1
