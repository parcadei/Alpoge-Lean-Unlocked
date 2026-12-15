module
public import P.ExistsAlgClosedValuationExtension_M28047

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family

namespace exists_nonzero_indexed_coordinate_eval

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem eval_universal_coeff_zero (hn : 0 < n) (x : WittCoordinateLift p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [exists_universal_support_polynomial, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem eval_witt_eq_aeval_frobenius (hn : 0 < n) (x : WittCoordinateLift p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, map_pow, aeval_X, eval_universal_coeff_zero hn]
  exact DFunLike.congr_fun hc f

theorem constant_coeff_universal_substitution (hn : 0 < n) (x : WittCoordinateLift p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : Pol_101 K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact eval_universal_coeff_zero hn x (g l)

theorem homogeneous_coeff_family_ne_zero {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra eva_108
    exact hs (hh.coeff_eq_zero eva_108)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem exists_nonzero_tensor_transform [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set h_loc_15866 := (iterateFrobenius K p m).mapMatrix Y
  have dif_105 : h_loc_15866.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra szp_100
  push Not at szp_100
  refine dif_105 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← szp_100 b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [h_loc_15866, iterateFrobenius_def]

end exists_nonzero_indexed_coordinate_eval

open exists_nonzero_indexed_coordinate_eval in
theorem final_polynomial_specialization : exists_nonzero_indexed_coordinate_eval := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn h_monic_17 hsurj hh hx
  have h_loc_16210 : ∀ f, ev K _ x (disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := eval_witt_eq_aeval_frobenius hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have height_bihomogeneous_le : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => exists_nonzero_tensor_transform (n - 1) _ (hx' i).2.2.2 (homogeneous_coeff_family_ne_zero hsurj (hh i).1 (hh i).2)
  choose b hb using height_bihomogeneous_le
  refine ⟨b, ?_⟩
  simp only [indexed_analytic_coordinates, witt_coordinate_data, integral_model_variable, denominator_coordinate, parameter_coordinate_1, map_mul, map_prod, map_pow, map_sum, map_smul,
    h_loc_16210, aeval_X, smul_eq_mul, constant_coeff_universal_substitution hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
