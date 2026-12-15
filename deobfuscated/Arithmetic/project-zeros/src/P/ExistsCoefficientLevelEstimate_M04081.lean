module

public import P.FiniteMatrixCondition_M52442
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.InvFunApplyProjectiveLift_M51185
public import P.SquareCornerBounds_M94311
public import P.EtaleSolutionProductRatio_M96269
public import P.ExistsNonzeroMinorAndLargerVanish_M09775

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace finite_matrix_condition

variable {p : ℕ} [Fact p.Prime]

theorem det_teichmuller_update {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem mul_diagonal_eq_scale_witt_column {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ)
    (w : Matrix σ A (witt_vector_ring p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))) = scale_witt_column l t w := by
  ext α k
  rw [Matrix.mul_diagonal, scale_witt_column, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem exists_coefficient_level_estimate {W : PrimeLocalAnalysis.prime_measure_space_2 p} (u : (Ari_102.Pri_101.Moc_101 W.M)ˣ) :
    ∃ (Φ : W.M.toint_102.Hom W.M.toint_102) (hΦ : Fin_101.is_measure_preserving Φ), ∀ x, induced_element_map hΦ x = Ari_102.Pri_101.unit_action_hom u • x := by
  obtain ⟨Φ, hΦ, app⟩ := Fin_101.exists_measure_preserving_transform u
  exact ⟨Φ, hΦ, fun x => Mri_100.ext (funext fun s => by rw [Ari_102.Pri_101.induced_element_step, Ari_102.Pri_101.scalar_action_transforms_filtration_steps, app])⟩

theorem eventually_div_pow_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end finite_matrix_condition

open finite_matrix_condition in
theorem finite_matrix_condition_holds_2 : finite_matrix_condition := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨det_teichmuller_update l t, fun Z I τ _ _ L a int_109 hL => ⟨Z, int_109, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendsto_abs_eval_sub⟩ := rule.witt_transform_of_linear_independent Z l int_109
  choose c hc using fun i => tendsto_abs_eval_sub (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => eventually_div_pow_le (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_diff_47⟩ := exists_coefficient_level_estimate (N.tor p D (transform_padic_unit D t))
  obtain ⟨Ψ, hΨ, h_mem_1374⟩ := exists_coefficient_level_estimate (N.tor p D (transform_padic_unit D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_mem_1374, h_diff_47, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_diff_47, mul_diagonal_eq_scale_witt_column]
    exact (hD.1 i).mono (hD.2 i)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
