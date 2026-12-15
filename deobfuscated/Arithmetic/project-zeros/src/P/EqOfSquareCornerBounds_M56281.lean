module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.ExistsUniformTraceBound_M39365
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (SquareCornerBounds unit_action_hom Sig_100)

namespace teichmuller_diagonal_identity_1

variable {p : ℕ} [Fact p.Prime]

def witt_unit_matrix {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : Matrix σ σ (witt_vector_ring p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p) else 1

theorem witt_unit_matrix_empty {σ : Type} [DecidableEq σ] (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    witt_unit_matrix ∅ t = 1 := by
  simp [witt_unit_matrix]

theorem witt_unit_matrix_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    witt_unit_matrix Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
  simp [witt_unit_matrix]

theorem witt_unit_matrix_insert [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : witt_unit_matrix (insert β s) t = scale_witt_column β (t β) (witt_unit_matrix s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [witt_unit_matrix, scale_witt_column, hβ]
    · simp [witt_unit_matrix, scale_witt_column, Matrix.diagonal_apply_ne _ hα]
  · simp [witt_unit_matrix, scale_witt_column, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem witt_unit_matrix_basis [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    IntegralDifferentialBasis (witt_unit_matrix s t) := by
  let u : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (witt_unit_matrix s t α l).coeff 0) = u • fun α => Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [witt_unit_matrix, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [witt_unit_matrix, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IntegralDifferentialBasis
  rw [e]
  exact (Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ).linearIndependent.units_smul u

theorem eq_of_square_corner_bounds_1 (lim : prime_measure_square_corner_bounds) {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} (N : Sig_100 M) {y z : M.F} (hy : N.weighted_witt_matrix_condition y)
    (s : ℕ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) (h : filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => unit_action_hom (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => Ari_102.Pri_101.uni_112 fun a => Sig_100.sta_104 (hy a) _
  rw [fix] at h
  have const : filtration_converges_at_prime p (fun _ => y) y := ⟨0, .of_forall fun _ => SquareCornerBounds.exists_root_reflection_matrix y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end teichmuller_diagonal_identity_1

open teichmuller_diagonal_identity_1 in
theorem modular_matrix_criterion_aux : teichmuller_diagonal_identity_1 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (witt_unit_matrix s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [witt_unit_matrix_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_le_267, h_loc_20120⟩ := hR.witt_transform_of_linear_independent E β hE
      have h := h_loc_20120 (witt_unit_matrix s t) a (t β) (witt_unit_matrix_basis s t)
      beta_reduce at h h_le_267
      rw [ih, ← witt_unit_matrix_insert hβ] at h
      exact eq_of_square_corner_bounds_1 lim N (h_le_267 a) _ h
  simpa [witt_unit_matrix_univ] using key Finset.univ

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
