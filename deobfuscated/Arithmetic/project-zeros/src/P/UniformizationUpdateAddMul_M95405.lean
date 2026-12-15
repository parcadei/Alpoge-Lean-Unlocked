module

public import P.ResidueRingMatrixBound_M02025
public import P.DetElementaryMatrix_M40806
public import P.LiftedBasisOfIsUnitDet_M74115
public import P.EqOfSquareCornerBounds_M56281
public import P.ExistsCoefficientLevelEstimate_M04081
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (SquareCornerBounds unit_action_hom Sig_100)

namespace modular_matrix_condition_2

variable {p : ℕ} [Fact p.Prime]

open row_add_invariance_criterion

theorem elementary_matrix_zero {σ : Type} [DecidableEq σ] (α γ : σ) : elementary_matrix α γ (0 : witt_vector_ring p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [elementary_matrix, Matrix.updateRow_ne hk]

theorem teichmuller_diagonal_identity {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    elementary_matrix α γ ((p : witt_vector_ring p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))) *
        elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [elementary_matrix, h, mul_comm]
    · simp [elementary_matrix, Pi.single_apply, hl, h]
  · simp [elementary_matrix, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem map_elementary_matrix_prime_pow {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (elementary_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_ring p) = elementary_matrix α γ ((p : witt_vector_ring p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Pi.single_apply]
  · simp [elementary_matrix, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem elementary_matrix_mul_eq_update {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → characteristic_locus → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((elementary_matrix α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [elementary_matrix, Matrix.one_apply, hk]

theorem uniformization_update_add_mul {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → characteristic_locus → ZMod q}
    (hE : siegel_uniformization_1 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    siegel_uniformization_1 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (PrimeLocalAnalysis.uniform_fibers_of_equiv f)

end modular_matrix_condition_2

open modular_matrix_condition_2 row_add_invariance_criterion in
theorem modular_matrix_condition_holds_8 : modular_matrix_condition_2 := by
  intro lim h_loc_6413 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t eva_108 hE h_loc_9611
  show ξ E (elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : witt_vector_ring p, IntegralDifferentialBasis (elementary_matrix α γ c) := fun c =>
    residue_ring_matrix_condition_1.lifted_basis_of_is_unit_det _ (by rw [det_elementary_matrix eva_108]; exact isUnit_one)
  have hU := uniformization_update_add_mul hE eva_108 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := elementary_matrix_mul_eq_update (p := p) eva_108 i E
  have int : ξ E (elementary_matrix α γ ((p : witt_vector_ring p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → characteristic_locus → ZMod (p ^ n) => siegel_uniformization_1 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (elementary_matrix α γ ((p : ℤ) ^ i)) 1 a hE hU' (residue_ring_matrix_condition_1.lifted_basis_of_is_unit_det 1 (by simp))
    have e : 1 * (elementary_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_ring p) = elementary_matrix α γ ((p : witt_vector_ring p) ^ i) := by
      rw [Matrix.one_mul, map_elementary_matrix_prime_pow]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.finite_polynomial_system_estimate E a α γ i 1 eva_108 hE h_loc_9611)
  by_cases ht : t = 0
  · subst ht
    have e : elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, elementary_matrix_zero]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := Units.mk0 t ht
  have local_condition_of_not_dvd : WittVector.teichmuller p t = WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p) := rfl
  have diag : ∀ E' : σ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p)))) a = ζ E' a := by
    intro E' hle_121
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) γ u) hle_121
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) γ u k : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : PrimeLocalAnalysis.padic_matrix_set_transform p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_loc_6413 lim p W n ζ ξ κ hn hp hex hR hT _ a (finite_matrix_condition.det_teichmuller_update γ u) diag E _ hE
    (frame ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p))) *
      elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p)) =
      scale_witt_column γ u (elementary_matrix α γ ((p : witt_vector_ring p) ^ i)) := by
    rw [← teichmuller_diagonal_identity eva_108 i u, finite_matrix_condition.mul_diagonal_eq_scale_witt_column]
  obtain ⟨N, keep, tor⟩ := hR.witt_transform_of_linear_independent E γ hE
  have h := tor (elementary_matrix α γ ((p : witt_vector_ring p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [local_condition_of_not_dvd]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| teichmuller_diagonal_identity_1.eq_of_square_corner_bounds_1 lim N (keep a) _ h

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
