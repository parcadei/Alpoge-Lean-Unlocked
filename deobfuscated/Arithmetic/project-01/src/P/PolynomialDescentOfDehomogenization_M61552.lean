import P.AffineRelationSystem_M41489
import P.HomogeneousEliminationData_M87227
import P.PrimeQuotientSubstitutionRelations_M97207
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.M.ValuedPolynomialEvaluation
end ValuedPolynomialAlgebra.M.ValuedPolynomialEvaluation
namespace AlgebraicCoordinates.M.ValuedPolynomialEvaluation
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.M.ValuedPolynomialEvaluation
variable [lie_coordinate_transform]
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial)
variable {M κ : ℕ} {K : Type} [Field K] (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K)
theorem weighted_derivative_preserves_homogeneity {P : OrthogonalTripotentDecomposition (κ + 1) K} {m : ℕ} (h : P.IsHomogeneous m) : (weighted_derivative_sequence e n P).IsHomogeneous m :=
  one_mul m ▸ h.aeval _ fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [isHomogeneous_X _ _, .sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i, isHomogeneous_X _ _]
theorem eval_weighted_derivative_sequence (x : Fin (M + 1) → K) (P : OrthogonalTripotentDecomposition (κ + 1) K) :
    eval x (weighted_derivative_sequence e n P) = eval (Fin.cons (x (e 0)) (Fin.cons (∑ i, n i * x i) fun j => x (e j.succ))) P :=
  (aeval_bind₁ x _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))
theorem eval_scaled_correction (w : Fin (κ + 1) → K) (P : OrthogonalTripotentDecomposition (κ + 1) K) : eval w (is_homogeneous_det_1 P) = eval (Fin.cons 1 w) P :=
  (aeval_bind₁ w _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) fun _ => by simp)))
theorem complex_period_components {I : Ideal (OrthogonalTripotentDecomposition M K)} (h : ∀ P : OrthogonalTripotentDecomposition κ K, rename e P ∈ I → P = 0) : X (e 0) ∉ I := fun m =>
  X_ne_zero 0 (h (X 0) (by rwa [rename_X]))
theorem polynomial_descent_of_dehomogenization (fr : dehomogenization_coeff_spec_1) : intermediate_polynomial_condition_54 := fun M κ δ D σ b ⟨one, p, a, a0, sp⟩ => by
  obtain ⟨L, _, _, x, hx⟩ := Moc_101.gen D.prime
  have hf := fun N d u => ((fr base_field N d).1 u).1
  have h0 := complex_period_components _ p.ind
  have hA := fun i => weighted_derivative_preserves_homogeneity σ.e (b ∘ σ.n) (hf _ _ (b ∘ σ.a i))
  have hE := fun i => ((hA i).mul (isHomogeneous_X _ (σ.e 0))).sub ((hA (σ.e 0)).mul (isHomogeneous_X _ i))
  have hH := (p.key _ _ (hf _ _ _)).2 dvd_rfl
  have x1 : x (σ.e 0) ≠ 0 := fun z => h0 ((hx _).1 ((aeval_X _ _).trans z))
  have mem : ∀ {P m}, P.IsHomogeneous m → (σ.point_lies_in_open b P ↔ P ∈ D.I) := fun {P m} h => by
    rw [HomogeneousMonomialCircuit.point_lies_in_open, show bind₁ (fun i => is_homogeneous_det_1 (σ.A b i)) P = is_homogeneous_det_1 (aeval (σ.A b) P) from (comp_aeval_apply _ is_homogeneous_det_1 P).symm,
      ← p.key _ _ (h.aeval _ fun _ => hf _ _ _), ← hx, ← hx, comp_aeval_apply, comp_aeval_apply,
      show (fun i => aeval x (weighted_derivative_sequence σ.e (b ∘ σ.n) (σ.A b i))) = (aeval x (σ.π b (σ.A b (σ.e 0))) / x (σ.e 0)) • x from _root_.funext fun i => by
        have := (hx _).2 (p.eq i)
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ x1],
      Moc_101.aeval_smul_of_homogeneous_2 h, mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mt (hx _).1 p.off) x1))]
  have mF : ∀ {P m}, P.IsHomogeneous m → (σ.point_lies_in_open b (bind₁ (σ.F b) P) ↔ P ∈ D.I) := fun {P m} h => by
    refine (mem (h.aeval _ fun _ => hf _ _ _)).trans (Iff.trans ?_ ⟨Moc_101.prime_quotient_substitution_relations D.prime D.hom D.induced_element_map (two_pos.trans_le D.two).ne' D.maps D.nd,
      D.maps P⟩)
    rw [← hx, ← hx, comp_aeval_apply, aeval_bind₁, show (fun i => aeval x (σ.F b i)) = algebraMap base_field L a • fun i => aeval x (D.F i) from
      _root_.funext fun i => by simpa [sub_eq_zero] using (hx _).2 (sp i).1, Moc_101.aeval_smul_of_homogeneous_2 h,
      mul_eq_zero_iff_left (pow_ne_zero _ ((map_ne_zero _).2 a0))]
  refine ⟨⟨one, p.minimal_relation_of_independent_eval, mt (mem (isHomogeneous_X _ _)).1 h0, fun j => ?_, (mF (weighted_derivative_preserves_homogeneity _ _ (hf _ _ _))).2 hH, fun i => (mF (hE i)).2 (p.eq i),
    fun m => (D.prime.mem_or_mem ((mF ((isHomogeneous_X _ _).mul (hA _))).1 m)).elim h0 p.off, fun i => (mem ((isHomogeneous_X_pow _ _).sub
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _)))).2 (sp i).2⟩, hA _, fun z m map_zeta_ratio_inv_action z0 => ?_⟩
  · simpa [is_homogeneous_det_1] using (p.key (σ.A b (σ.e j.succ) * X 0 - σ.A b (σ.e 0) * X j.succ.succ) _ (((hf _ _ _).mul (isHomogeneous_X _ _)).sub
      ((hf _ _ _).mul (isHomogeneous_X _ _)))).1 (by simpa [weighted_derivative_sequence] using p.eq (σ.e j.succ))
  have v : ∀ R, eval (Fin.cons (∑ i, (b ∘ σ.n) i * z i) fun j => z (σ.e j.succ)) (is_homogeneous_det_1 R) = eval z (σ.π b R) := fun R => by
    rw [eval_scaled_correction, eval_weighted_derivative_sequence, map_zeta_ratio_inv_action]
  refine ⟨_, (v _).trans (Moc_101.power_series_evaluation_condition.ev m hH), (v _).trans_ne z0, fun i => ?_⟩
  have := Moc_101.power_series_evaluation_condition.ev m (p.eq i)
  rwa [map_sub, map_mul, map_mul, eval_X, eval_X, map_zeta_ratio_inv_action, mul_one, sub_eq_zero, ← v, ← v] at this
end AlgebraicCoordinates.M.ValuedPolynomialEvaluation
