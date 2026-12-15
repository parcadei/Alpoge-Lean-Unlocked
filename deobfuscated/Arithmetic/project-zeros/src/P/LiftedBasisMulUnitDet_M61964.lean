module

public import P.FiniteMatrixCondition_M52442
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.PrimePowerLiftConditionReindex_M74183
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)
open Ari_102.PrimeLocalAnalysis (siegel_uniformization_1 prime_condition_of_surjective)

namespace residue_independence_of_det_one_frames

def embedding_matrix {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem embedding_matrix_sum {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((embedding_matrix i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [embedding_matrix]

theorem mul_embedding_matrix_inl {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (embedding_matrix i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [embedding_matrix]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [embedding_matrix, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_mul_embedding {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) : IntegralDifferentialBasis (M * (embedding_matrix i).map (Int.cast : ℤ → witt_vector_ring p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (embedding_matrix i).map (Int.cast : ℤ → witt_vector_ring p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, mul_embedding_matrix_inl]
  rw [h]
  exact hM

theorem lifted_basis_mul_unit_det {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (witt_vector_ring p)} {w : Matrix σ A (witt_vector_ring p)}
    (hL : IntegralDifferentialBasis L) (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (L * w) := by
  let f : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end residue_independence_of_det_one_frames

open residue_independence_of_det_one_frames in
theorem finite_matrix_bound_holds : residue_independence_of_det_one_frames := by
  intro trace_mul_nilpotent_eq_zero p _ _ W n ζ ξ κ _ _ _ rule mat_109 A σ I τ _ _ _ _ _ _ Z w L a int_109 hw hL
  classical
  obtain ⟨i, g, dif_105, hg⟩ := trace_mul_nilpotent_eq_zero p A σ w hw
  obtain ⟨V, h_loc_6571, -, -⟩ := rule.scaled_box_comparison (B := Unit) Z Z int_109 int_109
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (witt_vector_ring p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (witt_vector_ring p) := (embedding_matrix i).map (Int.cast : ℤ → witt_vector_ring p)
  let Q : Matrix A (A ⊕ Unit) (witt_vector_ring p) := (embedding_matrix (Function.Embedding.refl A)).map (Int.cast : ℤ → witt_vector_ring p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, dif_105]
  have h_le_6047 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, mul_embedding_matrix_inl]
      simp [g', e, P, Matrix.mul_apply, embedding_matrix, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, embedding_matrix, (hg α).1]
  obtain ⟨-, h_cont_63⟩ := mat_109 g' hdet'
  obtain ⟨E, hE, h_loc_19040⟩ := h_cont_63 (Sum.elim Z V) (fun j => L j * P) a h_loc_6571 fun j => lifted_basis_mul_embedding i (hL j)
  have hsub : siegel_uniformization_1 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (prime_condition_of_surjective (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := h_loc_19040 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hle_121 : (fun α ω => ∑ β, ((embedding_matrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact embedding_matrix_sum i (fun β => E β ω) α
  have h_loc_129 : (fun ω α => ∑ β, ((embedding_matrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact embedding_matrix_sum i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((embedding_matrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact embedding_matrix_sum (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h_loc_14667 : (fun ω l => ∑ β, ((embedding_matrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact embedding_matrix_sum (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (embedding_matrix i) (L j) (a j) hE (by rw [h_loc_129]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (embedding_matrix (Function.Embedding.refl A)) (L j * w) (a j) h_loc_6571
    (by rw [h_loc_14667]; exact int_109) (lifted_basis_mul_unit_det (hL j) hw)
  rw [hle_121] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_le_6047, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
