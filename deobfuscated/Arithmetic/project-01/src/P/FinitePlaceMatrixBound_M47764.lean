import P.ArithmeticVectorSubgroup_M13966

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
