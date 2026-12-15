import P.LogarithmicFieldHeight_M41448
import P.AnalyticLocalSection_M53365
import P.ExistsUnimodularOfEvalIndependent_M85080

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.One (lead)
open w_arith.AllDegreesForm_1 (logarithmic_field_height logarithmic_height_finite_place_condition)
open AbcStatement_1 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def finite_place_lattice (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def matrix_vector_height (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def ModularScaleParameters (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def matrix_compatibility_1 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ finite_place_lattice V Φ ∧ ∀ a ∈ finite_place_lattice V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      matrix_vector_height V (fun i => C i k) ≤ matrix_vector_height V a
end Defs

def uniform_denominator : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ finite_place_lattice V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def finite_lattice_vectors_of_bounded_height : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S →
  ∀ R : ℝ, {a | a ∈ finite_place_lattice V Φ ∧ matrix_vector_height V a ≤ R}.Finite

def exists_compatible_matrix_of_modular_scale : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∃ C, matrix_compatibility_1 V Φ C

def archimedean_matrix_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ matrix_vector_height V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < matrix_vector_height V a)

def monotone_column_height_of_compatible_matrix : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), matrix_compatibility_1 V Φ C →
  Monotone fun k => matrix_vector_height V (fun i => C i k)

def integral_field_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∀ C, matrix_compatibility_1 V Φ C → ∀ k,
  matrix_vector_height V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * logarithmic_field_height F)

def has_integral_basis_1 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∀ C, matrix_compatibility_1 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (matrix_vector_height V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F)

def finite_place_matrix_reduction : Prop := uniform_denominator → finite_lattice_vectors_of_bounded_height
def integral_field_of_number_field_integrality : Prop := finite_lattice_vectors_of_bounded_height → exists_compatible_matrix_of_modular_scale
def arithmetic_integrality_condition_1 : Prop := logarithmic_height_finite_place_condition → integral_field_bound

end w_arith.FixedDegree_1

end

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

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.Roth_1.Subspace_1 (quotient_chart_hom)
open scoped Classical

section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (n) in
def finite_place_subgroup (w : FinitePlace F) : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, w (a k) ≤ 1}
  add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
  zero_mem' k := by simp
  neg_mem' ha k := by simpa using ha k

def local_matrix_lattice (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (finite_place_subgroup n w).comap (Matrix.mulVecLin B).toAddMonoidHom

def finite_place_matrix_bound (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((finite_place_subgroup n w).addSubgroupOf (local_matrix_lattice w B)).index

def local_matrix_condition_2 (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1

def border_matrix (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs

def finite_place_approximation_integral_elsewhere : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1

def is_invertible_matrix : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (finite_place_matrix_bound w !![d] : ℝ) = (w d)⁻¹

def has_full_rank : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), local_matrix_condition_2 w U →
  finite_place_matrix_bound w (U * B) = finite_place_matrix_bound w B ∧ finite_place_matrix_bound w (B * U) = finite_place_matrix_bound w B

def finite_place_bordered_matrix_factorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  finite_place_matrix_bound w (border_matrix d B) = finite_place_matrix_bound w !![d] * finite_place_matrix_bound w B

def elimination_polynomial_at_none : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    local_matrix_condition_2 w U ∧ local_matrix_condition_2 w V ∧ U * B * V = border_matrix d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def number_field_matrix_condition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (finite_place_matrix_bound w B : ℝ) = (w B.det)⁻¹

def matrix_height_estimate : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G).index

def matrix_rank_condition_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    finite_place_constraint_set M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}

def matrix_denominator_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixed_index_place p = w → |(Ψ *ᵥ quotient_chart_hom F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def absolute_value_estimate_of_matrix_denominator : Prop := matrix_denominator_condition → absolute_value_estimate_condition
def finite_place_number_field_matrix_condition : Prop := is_invertible_matrix → has_full_rank → finite_place_bordered_matrix_factorization →
  elimination_polynomial_at_none → number_field_matrix_condition_10
def finite_place_bound_matrix_condition : Prop := finite_place_approximation_integral_elsewhere → number_field_matrix_condition_10 → matrix_height_estimate
def local_matrix_estimate : Prop := exists_nonsingular_row_minor → maximal_minor_row_expansion → matrix_rank_condition_2
def matrix_specialization_bound : Prop := matrix_rank_condition_2 → matrix_height_estimate → exp_neg_le_subgroup_index_of_minor_bounds

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem absolute_value_condition_of_matrix (hA : finite_place_approximation_integral_elsewhere) (hP : is_invertible_matrix)
    (hU : has_full_rank) (hB : finite_place_bordered_matrix_factorization) (hE : elimination_polynomial_at_none)
    (h_loc_6968 : finite_place_number_field_matrix_condition) (h_loc_16225 : finite_place_bound_matrix_condition) (hIM : exists_nonsingular_row_minor)
    (projective_scalar_extension : maximal_minor_row_expansion) (h_loc_21044 : local_matrix_estimate) (h_loc_3728 : matrix_specialization_bound) :
    exp_neg_le_subgroup_index_of_minor_bounds :=
  h_loc_3728 (h_loc_21044 hIM projective_scalar_extension) (h_loc_16225 hA (h_loc_6968 hP hU hB hE))

theorem lattice_embedding_of_matrix_bounds (hF : matrix_denominator_condition) (hB : absolute_value_estimate_of_matrix_denominator) :
    lattice_embedding_estimate :=
  fun _ => hB hF

end w_arith.FixedDegree_1
