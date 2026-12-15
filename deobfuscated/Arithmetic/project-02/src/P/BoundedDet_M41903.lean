module
public import P.LinearSystemSolutionQuotSizeBound_M27645

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix
open Fintype (card)

namespace linear_system_solution_quot_size_bound

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem aeval_matrix_det (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem bounded_update_col {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded_1 g (M i k)) (hb : ∀ i, Bounded_1 g (b i)) (i k : ι) :
    Bounded_1 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem bounded_det_2 (hL : bombieri_lang_height_conjecture_1) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (hM : ∀ i k, Bounded_1 g (M i k)) :
    Bounded_1 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem derivation_complement_of_bracket (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, wed_100, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact wed_100 (hA v hAv)

theorem det_mul_coord_eq_det_update_col (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end linear_system_solution_quot_size_bound

open linear_system_solution_quot_size_bound in
theorem kernel_embedding_estimate : linear_system_solution_quot_size_bound := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, bounded_det_2 hL _ (bounded_update_col M b j hM hb), bounded_det_2 hL M hM, ?_, ?_⟩
  · rw [aeval_matrix_det]
    exact derivation_complement_of_bracket A hA
  · rw [aeval_matrix_det, aeval_matrix_det, Matrix.map_updateCol]
    exact det_mul_coord_eq_det_update_col A _ y hA (by rw [hmul]; ext i; exact hy i) j

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
