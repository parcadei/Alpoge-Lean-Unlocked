import P.EventuallyReduceMulSpanPow_M94571
import P.ContDiffAtSmulFderivApply_M33808
import P.EvAlgebraMapMul_M96533

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
open Matrix MvPolynomial finite_scale_index.polynomial_differential_condition_15.K
open W (BoundedAlgebraicInteger TaggedMatrixPreservation coordinate_set_bound_1 differential_anticommutes_with_action deriv_eval_eq_sum_linear_coeff_mul_deriv exists_auxiliary_polynomial_degree_bound)
open finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation (ev_algebra_map_mul)
variable {D : IsHypersurfacePresentation} {M w d d' : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)} {t f g : complex_coordinate_condition D.n ℝ → ℂ} {B B' V : ℝ}

variable (M w d S t f B) in
def lowering_eq_inv_smul_raising : Prop := D.OrthogonalTripotentDecomposition M (w * d) f ∧ ∀ y ∈ S, BoundedAlgebraicInteger B (t y ^ d * f y)
theorem lowering_eq_inv_smul_raising.mono (h : lowering_eq_inv_smul_raising M w d S t f B) (l : B ≤ B') : lowering_eq_inv_smul_raising M w d S t f B' := ⟨h.1, fun y m => W.IntegralLinearIndependence.mono (h.2 y m) l⟩
theorem lowering_eq_inv_smul_raising.exi_106 (h : lowering_eq_inv_smul_raising M w d S t f B) : lowering_eq_inv_smul_raising M w d S t (fun y => (-1) ^ 1 * f y) B :=
  ⟨tripotent_decomposition_const_mul_1 _ h.1, fun y m => by rw [mul_left_comm]; exact W.IntegralLinearIndependence.root_weight_of_positive_form (h.2 y m) 1⟩
theorem lowering_eq_inv_smul_raising.witt_filtration_finset_prod {ι : Type} [Fintype ι] {F : ι → complex_coordinate_condition D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i, lowering_eq_inv_smul_raising M w (a i) S t (F i) B) :
    lowering_eq_inv_smul_raising M w (∑ i, a i) S t (fun y => ∏ i, F i y) (Fintype.card ι * B) :=
  ⟨by rw [Finset.mul_sum]; exact orthogonal_decomposition_mul _ fun i _ => (h i).1, fun y m => by
    have := W.IntegralLinearIndependence.witt_filtration_finset_prod Finset.univ _ (fun _ => B) fun i _ => (h i).2 y m
    rwa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this⟩
theorem lowering_eq_inv_smul_raising.pow (h : lowering_eq_inv_smul_raising M w d S t f B) (n : ℕ) : lowering_eq_inv_smul_raising M w (n * d) S t (fun y => f y ^ n) (n * B) :=
  ⟨by rw [mul_left_comm]; exact orthogonal_decomposition_pow h.1 n, fun y m => by rw [pow_mul', ← mul_pow]; exact W.IntegralLinearIndependence.pow (h.2 y m) n⟩
theorem lowering_eq_inv_smul_raising.det {n : ℕ} {F : Fin n → Fin n → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i j, lowering_eq_inv_smul_raising M w d S t (F i j) B) :
    lowering_eq_inv_smul_raising M w (n * d) S t (fun y => (of fun i j => F i j y).det) (n * (B + n)) := by
  refine ⟨?_, fun y m => ?_⟩
  · simp only [det_apply', of_apply]
    refine tripotent_decomposition_sum _ fun σ _ => tripotent_decomposition_const_mul_1 _ ?_
    have := orthogonal_decomposition_mul Finset.univ fun i _ => (h (σ i) i).1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm] at this
  · have := W.IntegralLinearIndependence.det (t y ^ d • of fun i j => F i j y) fun i j => (h i j).2 y m
    rwa [det_smul, Fintype.card_fin, ← pow_mul'] at this
variable {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ}
variable (β f) in
def exists_glued_residue_data (y : complex_coordinate_condition D.n ℝ) : Fin (differential_anticommutes_with_action D + 1) → ℂ := Fin.cons (f y) fun i => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y
variable (c : ConvexCoordinateChart D β cd) {r Δ Q Z n : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (E : TaggedMatrixPreservation D M w z Δ) (matrix_transform_bound_mono_1 : coordinate_set_bound_1 D M Q S)
  (ht : ∀ y ∈ S, t y ≠ 0 ∧ ∀ i, BoundedAlgebraicInteger V (t y * z y i)) {Δ' : ℕ} (hΔ : Δ * M ^ D.n ^ 2 * w ^ differential_anticommutes_with_action D ≤ Δ')
  (int_109 : (differential_anticommutes_with_action D + 1) * (Δ' * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * 1) ≤ Z) (hQ : w * Z ≤ Q) (complex_coordinate_admissibility : Z ≤ V) (en : differential_anticommutes_with_action D ≤ n)
  {I : Fin (differential_anticommutes_with_action D + 1) → Fin r} (hI : exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ I) D.y₀ ≠ 0)
include c E matrix_transform_bound_mono_1 ht hΔ int_109 hQ complex_coordinate_admissibility en hI
omit hI in
theorem differentiable_germ_estimate {v : complex_coordinate_condition D.n ℝ → Option (Fin (differential_anticommutes_with_action D + 1)) → ℂ} (subspace_discrepancy : ∀ o, D.OrthogonalTripotentDecomposition M (w * 1) (v · o)) (wed_100 : ∀ y ∈ S, ∀ o, BoundedAlgebraicInteger V (t y * v y o))
    (hI : exists_auxiliary_polynomial_degree_bound D β (fun x i => v x (some i)) D.y₀ ≠ 0) (hw : D.DifferentiablePointGerm (exists_auxiliary_polynomial_degree_bound D β fun x i => v x (some i))) : ∃ d ≤ Z,
    ∃ p : Option (Fin (differential_anticommutes_with_action D + 1)) → complex_coordinate_condition D.n ℝ → ℂ, (∀ o, lowering_eq_inv_smul_raising M w d S t (p o) (evr_100 (n + 2) V)) ∧ (∃ y ∈ D.X, p none y ≠ 0) ∧
      ∀ y ∈ D.X, p none y • exists_glued_residue_data (v · none) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • exists_glued_residue_data (v · (some i)) β y := by
  classical
  obtain ⟨-, M0, -, wei_121, -⟩ := E.pos
  have m0 := analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D)
  have cont_diff_at_smul_fderiv_apply := c.cont_diff_at_smul_fderiv_apply E M0 wei_121 (wt := 1) (u := v) subspace_discrepancy matrix_transform_bound_mono_1 hQ (B := V) (fun y m => ⟨t y, (ht y m).1, fun o => by
    rw [Pi.one_apply, pow_one]; exact wed_100 y m o⟩) hΔ
  have e1 : (fun o : Option (Fin (differential_anticommutes_with_action D + 1)) => o.elim 1 fun _ => 1) = (1 : Option (Fin (differential_anticommutes_with_action D + 1)) → ℕ) := _root_.funext fun o => by cases o <;> rfl
  obtain ⟨F₀, a1, a2, -, a3⟩ := W.IntegralPolynomials_2.count_1 cont_diff_at_smul_fderiv_apply.deg 1 X fun o => by rw [congrFun e1 o]; exact isWeightedHomogeneous_X ℂ 1 o
  rw [e1] at a2
  rw [aeval_X_left_apply] at a3
  have ex : ∃ δ, δ ≤ Z ∧ ∃ F : MvPolynomial (Option (Fin (differential_anticommutes_with_action D + 1))) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      ∀ y ∈ D.X, eval (v y) F = 0 := ⟨_, int_109, F₀, a1, a2, fun y hy => Polynomial.C_eq_zero.1
        ((mul_eq_zero.1 ((W.IntegralPolynomials_2.homogeneous_aeval_mul_variable D.X 1 v a2 ⟨y, hy⟩).symm.trans (congrFun a3 ⟨y, hy⟩))).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))⟩
  obtain ⟨hermitian_coordinate_derivation, F, h_loc_22413, blm_100, h_loc_16658⟩ := Nat.find_spec ex
  have exi_136 := fun δ => Nat.find_min ex (m := δ)
  generalize Nat.find ex = δ at hermitian_coordinate_derivation blm_100 exi_136
  obtain ⟨G, symmetric_shear_conjugation, g1, g2⟩ := homogeneous_vanishing_of_polynomial_relation (S := S) (x := fun y => t y • v y) (s := n + 2)
    wed_100 h_loc_22413 blm_100 (fun y m => by rw [ev_algebra_map_mul blm_100, h_loc_16658 y (matrix_transform_bound_mono_1.1 m), mul_zero]) ((Nat.cast_le.2 hermitian_coordinate_derivation).trans complex_coordinate_admissibility)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have lift_compatibility_of_intertwining := matrix_transform_bound_mono_1.2 _ ((Nat.mul_le_mul_left w hermitian_coordinate_derivation).trans hQ) _ (homogeneous_eval_tripotent_decomposition (wt := 1) (u := v) subspace_discrepancy g1) fun y m =>
    (mul_eq_zero.1 ((ev_algebra_map_mul g1 (t y) (v y)).symm.trans (g2 y m).1)).resolve_left (pow_ne_zero _ (ht y m).1)
  have sum_range_mul_projector := fun o => homogeneous_eval_tripotent_decomposition (wt := 1) (u := v) subspace_discrepancy (g1.pderiv (i := o))
  have map_partial_sum := g1.sum_X_mul_pderiv
  have k : ∀ y ∈ D.X, eval (v y) (pderiv none G) • exists_glued_residue_data (v · none) β y =
      ∑ i, ((-1) ^ 1 * eval (v y) (pderiv (some i) G)) • exists_glued_residue_data (v · (some i)) β y := fun y hy => by
    simp only [pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    refine (Fintype.sum_option fun o => eval (v y) (pderiv o G) • exists_glued_residue_data (v · o) β y).symm.trans
      (_root_.funext fun a => (Finset.sum_apply _ _ _).trans (Fin.cases ?_ (fun a => ?_) a))
    · have := congrArg (eval (v y)) map_partial_sum
      rw [map_nsmul, lift_compatibility_of_intertwining y hy, smul_zero, map_sum] at this
      exact (Finset.sum_congr rfl fun o _ => by rw [map_mul, eval_X]; exact mul_comm _ _).trans this
    · exact (c.directional_derivative_eval_eq_sum (u := v) (fun o => (subspace_discrepancy o).1.1) G hy a).symm.trans ((c.directional_derivative_congr (f := fun x => eval (v x) G) (g := fun _ => 0) lift_compatibility_of_intertwining hy a).trans
        (deriv_const (0 : ℂ) (0 : ℂ)))
  refine ⟨δ - 1, tsub_le_self.trans hermitian_coordinate_derivation, fun o y => eval (v y) (pderiv o G), fun o => ⟨sum_range_mul_projector o, fun y m => by
    rw [← ev_algebra_map_mul g1.pderiv]; exact (g2 y m).2 o⟩, by_contra fun z0 => ?_, k⟩
  have d0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨a, rfl⟩ : ∃ a, G = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g1)⟩
    exact symmetric_shear_conjugation (by rw [(eval_C a).symm.trans (lift_compatibility_of_intertwining _ m0), map_zero])
  have map_zeta_ratio_inv_action : ∀ y ∈ D.X, eval (v y) (pderiv none G) = 0 := fun y hy => by_contra fun n => z0 ⟨y, hy, n⟩
  refine symmetric_shear_conjugation ((smul_eq_zero.1 (map_partial_sum.symm.trans (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (by_contra fun n =>
    exi_136 (δ - 1) (by omega) ⟨tsub_le_self.trans hermitian_coordinate_derivation, _, n, g1.pderiv, ?_⟩)))).resolve_left d0)
  obtain _ | i := o
  · exact map_zeta_ratio_inv_action
  refine (c.det_pow_mul_prod_det_eq (sum_range_mul_projector _).1.1 hw fun y hy => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)).resolve_right fun q => hI (q _ m0)
  have := k y hy
  rw [map_zeta_ratio_inv_action y hy, zero_smul] at this
  exact (mul_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := of fun i => exists_glued_residue_data (v · (some i)) β y)
    (v := fun i => (-1) ^ 1 * eval (v y) (pderiv (some i) G)) n ((vecMul_eq_sum _ _).trans this.symm)) i)).resolve_left (by simp)

theorem row (hw : D.DifferentiablePointGerm (exists_auxiliary_polynomial_degree_bound D β fun x => z x ∘ I)) (j : Fin r) : ∃ d ≤ Z, ∃ p : Option (Fin (differential_anticommutes_with_action D + 1)) → complex_coordinate_condition D.n ℝ → ℂ, (∀ o, lowering_eq_inv_smul_raising M w d S t (p o) (evr_100 (n + 2) V)) ∧
    (∃ y ∈ D.X, p none y ≠ 0) ∧ ∀ y ∈ D.X, p none y • exists_glued_residue_data (z · j) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • exists_glued_residue_data (z · (I i)) β y :=
  differentiable_germ_estimate c E matrix_transform_bound_mono_1 ht hΔ int_109 hQ complex_coordinate_admissibility en (v := fun y o => z y (o.elim j I)) (fun o => by rw [mul_one]; exact E.exists_valuation_comparison_family _) (fun y m _ => (ht y m).2 _) hI hw

theorem exists_bounded_integral_realization (rZ : r ≤ Z) (eZ : differential_anticommutes_with_action D + 1 ≤ Z) (hw : ∀ J, D.DifferentiablePointGerm (exists_auxiliary_polynomial_degree_bound D β fun x => z x ∘ J)) : ∃ d ≤ Z * (Z * Z),
    ∃ G : (Fin (differential_anticommutes_with_action D + 1) → Fin r) → complex_coordinate_condition D.n ℝ → ℂ, (∀ J, lowering_eq_inv_smul_raising M w d S t (G J) (V * (V * evr_100 (n + 2) V + V))) ∧ (∃ y ∈ D.X, G I y ≠ 0) ∧
      ∀ J J', ∀ y ∈ D.X, G J y * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J') y = G J' y * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y := by
  classical
  choose d hermitian_coordinate_derivation p p1 p2 projection_eq_of_bracket_eq_zero using row c E matrix_transform_bound_mono_1 ht hΔ int_109 hQ complex_coordinate_admissibility en hI (hw I)
  have vanish_of_mul_vec_eq_zero : 0 ≤ V := Z.cast_nonneg.trans complex_coordinate_admissibility
  have exi_122 : 0 ≤ evr_100 (n + 2) V := by unfold evr_100; positivity
  have polynomial_eval_at_point : ((differential_anticommutes_with_action D + 1 : ℕ) : ℝ) ≤ V := (Nat.cast_le.2 eZ).trans complex_coordinate_admissibility
  obtain ⟨A, a1, a2⟩ : ∃ A : Fin r → Fin (differential_anticommutes_with_action D + 1) → complex_coordinate_condition D.n ℝ → ℂ, (∀ j i, lowering_eq_inv_smul_raising M w (∑ j, d j) S t (A j i) (V * evr_100 (n + 2) V)) ∧
      ∀ y ∈ D.X, ∀ j, (∏ j, p j none y) • exists_glued_residue_data (z · j) β y = ∑ i, A j i y • exists_glued_residue_data (z · (I i)) β y := by
    refine ⟨fun j i y => ∏ l, (if l = j then fun y => (-1) ^ 1 * p l (some i) y else p l none) y, fun j i => (lowering_eq_inv_smul_raising.witt_filtration_finset_prod fun l => by
      split_ifs; exacts [(p1 l _).exi_106, p1 l _]).mono (mul_le_mul_of_nonneg_right (by
        rw [Fintype.card_fin]; exact (Nat.cast_le.2 rZ).trans complex_coordinate_admissibility) exi_122), fun y hy j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, projection_eq_of_bracket_eq_zero j y hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, smul_smul]
    exact congrArg (fun u => (u * _) • _) (Finset.prod_congr rfl fun l h => by rw [if_neg (Finset.ne_of_mem_erase h)])
  have product_coordinate_model_of_automorphic_norm := fun J : Fin (differential_anticommutes_with_action D + 1) → Fin r => lowering_eq_inv_smul_raising.det fun a i => a1 (J a) i
  have k : ∀ J : Fin (differential_anticommutes_with_action D + 1) → Fin r, ∀ y ∈ D.X, (∏ j, p j none y) ^ (differential_anticommutes_with_action D + 1) * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y =
      (of fun a i => A (J a) i y).det * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ I) y := fun J y hy => by
    have : (∏ j, p j none y) • (of fun a => exists_glued_residue_data (z · (J a)) β y) = (of fun a i => A (J a) i y) * of fun i => exists_glued_residue_data (z · (I i)) β y :=
      Matrix.ext fun a b => (congrFun (a2 y hy (J a)) b).trans (Finset.sum_apply _ _ _)
    have := congrArg det this
    rwa [det_smul, det_mul, Fintype.card_fin] at this
  refine ⟨_, Nat.mul_le_mul eZ ((Finset.sum_le_card_nsmul _ _ Z fun j _ => hermitian_coordinate_derivation j).trans (by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right Z rZ)), _, fun J => (product_coordinate_model_of_automorphic_norm J).mono (by gcongr), ?_,
      fun J J' y hy => sub_eq_zero.1 ((c.det_pow_mul_prod_det_eq (f := fun y => (of fun a i => A (J a) i y).det * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J') y -
        (of fun a i => A (J' a) i y).det * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y) ((period_comparison_family D).sub_mem ((period_comparison_family D).mul_mem (product_coordinate_model_of_automorphic_norm J).1.1.1 (hw J'))
          ((period_comparison_family D).mul_mem (product_coordinate_model_of_automorphic_norm J').1.1.1 (hw J))) (hw I) fun y hy => by
            linear_combination exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y * k J' y hy - exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J') y * k J y hy).resolve_right
              (fun q => hI (q _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)) y hy)⟩
  obtain ⟨y, hy, v⟩ := c.eq_of_power_products_eq (fun o : Option (Fin r) => o.elim (exists_auxiliary_polynomial_degree_bound D β fun x => z x ∘ I) fun j => p j none) fun o => by
    cases o; exacts [hw I, (p1 _ _).1.1.1]
  exact ⟨y, hy, left_ne_zero_of_mul ((k I y hy).symm.trans_ne (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ q =>
    let ⟨x, hx, n⟩ := p2 j; n (v (some j) q x hx))) fun q => hI (v none q _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)))⟩

end finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
