import P.MatrixMeasureMulLe_M94434
import P.PrimeQuotientSubstitutionRelations_M82318
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates.EtaleSolution
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation adjoint_mem_and_neg_eigenvalue Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
variable {D : IsHypersurfacePresentation} {r r' s b b' M : ℕ} {ζ : V s}

def galois_valuation_estimate (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem normalized_coordinate_self_1 {i : Fin r} {x : V r} (h : x i ≠ 0) : galois_valuation_estimate i x i = 1 := inv_mul_cancel₀ h
theorem valuation_and_support_of_homogeneous_eq {i : Fin r} {x x' : V r} (h : HomogeneousEliminationData x x') : galois_valuation_estimate i x' = galois_valuation_estimate i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [galois_valuation_estimate, galois_valuation_estimate, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem rational_matrix_condition_of_etale_solutions {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : galois_valuation_estimate i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem eventually_ne_zero_and_analytic_chart (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (c : holds_after_finite_extension.HomogeneousConePresentation D) {θ : complex_coordinate_condition D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.affine_pullback_mem) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => galois_valuation_estimate i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((dyadic_quadratic_valuation_bound D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem linear_le_power_bound {x w : ℝ} {c : ℕ} (l : c ≤ b) (evr_100 : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ exists_uniform_valuation_bound_of_is_algebraic b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 evr_100
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : complex_coordinate_condition D.n ℝ → V r) (θ' : complex_coordinate_condition D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def Pol_101 : Set (complex_coordinate_condition D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (galois_valuation_estimate i (θ y)) (h m) ≠ 0}
def ψ (y : complex_coordinate_condition D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (galois_valuation_estimate i (θ y)) (h m))⁻¹) (Fin.append (galois_valuation_estimate i (θ y)) (galois_valuation_estimate i' (θ' y)))
variable {θ θ' i i' h}
theorem psi_cast_add (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (galois_valuation_estimate i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem valuation_append_apply (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (galois_valuation_estimate i (θ y)) (galois_valuation_estimate i' (θ' y)) l := Fin.append_right _ _ l
theorem psi_middle_block (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = galois_valuation_estimate i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem psi_right_coordinate (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = galois_valuation_estimate i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (lv : finite_scale_index.F.CanonicalHeights_1) (c : holds_after_finite_extension.HomogeneousConePresentation D) {𝒯 h_arg_14064} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' h_arg_14064) (lie_word_functional_list : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, complex_polynomial_condition_2 ζ (b + 1) (h m)) (g : stable_under_bounded_equations ζ b {p | ∃ u u', joint_value_condition D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ Pol_101 θ θ' i i' h, ∃ γ ∈ D.norm_kronecker_eq_mul M, ‖arithmeticAction_1 γ y‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b' ‖ψ θ θ' i i' h y‖) : MultiplicativeBifiltration D M θ' ζ b' (Pol_101 θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [psi_right_coordinate]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := eventually_ne_zero_and_analytic_chart dyadic_quadratic_valuation_bound c B.integral_of_derivation_valuation_bounds u v
    obtain ⟨a3, le_one_sub_inv_mul⟩ := eventually_ne_zero_and_analytic_chart dyadic_quadratic_valuation_bound c B'.integral_of_derivation_valuation_bounds u v'
    have iterate_two_pow_le_ack : ∀ m, AnalyticAt ℂ (fun x => eval (galois_valuation_estimate i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((analytic_matrix_data.Ab.mem_eval_image_iff c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (iterate_two_pow_le_ack m).continuousAt.eventually_ne (w m))))), fun k => (analytic_matrix_data.Ab.analytic_iff_analytic_at_chart c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [psi_cast_add]; exact (iterate_two_pow_le_ack m).inv (w m)
    · simp only [psi_middle_block]; exact a2 k
    · simp only [psi_right_coordinate]; exact le_one_sub_inv_mul k
  · have m : arithmeticAction_1 γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := valuation_and_support_of_homogeneous_eq (i := i) ((B.sep y u _ m).2 ⟨γ, fib_100.generated_le_of_subset lie_word_functional_list a, rfl⟩)
    obtain ⟨e', f'⟩ := valuation_and_support_of_homogeneous_eq (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, complex_polynomial_condition_2 ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (integral_lattice_functional_subadditive (complex_polynomial_condition_sub (polynomial_condition_mul_var_1 j a) eq_one_of_zpow_eq_one) l')).1
  have shifted_commutator_sandwich_eq_zero : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (integral_lattice_functional_subadditive eq_one_of_zpow_eq_one (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (valuation_append_apply y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (integral_lattice_functional_subadditive (complex_polynomial_condition_rename (Fin.natAdd_injective _ 2) a) (by omega))
  have bracket_quadratic_form_le : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have definable_formula_exists_arrays : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := rational_matrix_condition_of_etale_solutions ((bracket_quadratic_form_le i).symm.trans (shifted_commutator_sandwich_eq_zero _ ((psi_middle_block y i).trans (normalized_coordinate_self_1 v))))
  obtain ⟨e2, f2⟩ := rational_matrix_condition_of_etale_solutions ((definable_formula_exists_arrays i').symm.trans (shifted_commutator_sandwich_eq_zero _ ((psi_right_coordinate y i').trans (normalized_coordinate_self_1 v'))))
  have mul_106 : ∀ j, p (Fin.castAdd _ j) * eval (galois_valuation_estimate i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (complex_polynomial_condition_rename (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext bracket_quadratic_form_le, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (psi_middle_block y), psi_cast_add, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (mul_106 j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [psi_cast_add]; exact (eq_inv_of_mul_eq_one_left (mul_106 j)).symm
  · rw [psi_middle_block, bracket_quadratic_form_le, e1]
  · rw [psi_right_coordinate, definable_formula_exists_arrays, e2]

theorem isi_100 {y} (u : y ∈ Pol_101 θ θ' i i' h) : ‖galois_valuation_estimate i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖galois_valuation_estimate i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => psi_middle_block (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (normalized_coordinate_self_1 u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem exists_polynomial_relation_of_finrank_lt {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ Pol_101 θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.theta_family_height D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := isi_100 u
  have polynomial_bound_by_sixth_power := (psi_cast_add y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have eight_mul_sq_le_add_three_cube := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖galois_valuation_estimate i (θ y) l‖ / ‖galois_valuation_estimate i (θ y)‖ := fun l => by
    rw [galois_valuation_estimate, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [psi_cast_add, e, map_prod, eval_X, norm_inv, norm_prod] at polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ eight_mul_sq_le_add_three_cube (polynomial_bound_by_sixth_power.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ power_growth_estimate_of_le_pow
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) eight_mul_sq_le_add_three_cube.le

theorem analytic_estimate_of_homogeneous_cone (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (lv : finite_scale_index.F.CanonicalHeights_1) (wz : fib_100.analytic_mv_polynomial_condition) (fr : dehomogenization_coeff_spec_1) (exists_subst_hom_preserving_constant : parabolic_automorphism_condition) : graded_system_of_generated_function_algebra := by
  rintro D C K M s ζ b b' ⟨⟨B, cont_diff_at_smul_fderiv_apply, ⟨M0, lie_word_functional_list, -⟩, r1, r2, bounded_analytic_chart_of_prime⟩, ⟨k, shifted_commutator_sandwich_eq_zero, wt, t, Q, t1, hQ⟩, ⟨nu, scaled_det_eq_of_mem_span⟩, co, transfer_invariant_valuation_predicate⟩ l
  classical
  have block_matrix_data := (C.base 3 three_pos dvd_rfl).1
  have entries_mem_product_coordinate_model := (C.base M M0 lie_word_functional_list).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B
  have evr_100 : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have exists_symplectic_action_with_shift : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) cont_diff_at_smul_fderiv_apply.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → cone_coordinate_coefficient K.toHomogeneousConePresentation (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (galois_valuation_estimate (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← is_admissible_matrix.homogeneous_ideal_vanishes_smul (hQ J).1, galois_valuation_estimate, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => Pol_101 (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.polynomial_sum_range_bound r1) (NumberFieldPolynomials_5.ad (j := 0) B exists_symplectic_action_with_shift evr_100)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) B (c (by decide)) r1)) (NumberFieldPolynomials_5.polynomial_sum_range_bound r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl block_matrix_data K.toHomogeneousConePresentation y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := block_matrix_data.model.exists_bounded_eliminant_of_invariant_family y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (entries_mem_product_coordinate_model.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) dyadic_quadratic_valuation_bound lv K.toHomogeneousConePresentation block_matrix_data entries_mem_product_coordinate_model lie_word_functional_list
    ((NumberFieldPolynomials_5.ad B (c (by decide)) (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound r1) (NumberFieldPolynomials_5.polynomial_sum_range_bound r2))).trans l) ((NumberFieldPolynomials_5.ad (b := 3) B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨integral_lattice_functional_subadditive (hQ J).2.1 b.le_succ, integral_lattice_functional_subadditive (prod_vars_polynomial_bound T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) transfer_invariant_valuation_predicate fun y u => by
    obtain ⟨γ, g1, g2⟩ := scaled_det_eq_of_mem_span y u.1 _ (by positivity) (exists_polynomial_relation_of_finrank_lt m r1 rfl u)
    obtain ⟨τ, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := co γ g1
    refine ⟨_, level_subgroup_of_matrix_and_polynomial, linear_le_power_bound ((NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound cont_diff_at_smul_fderiv_apply.1) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.ad (j := 0) (a := b) B le_rfl evr_100))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [local_approximation_bound.matrix_mul_action_eq_comp_apply, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (norm_arithmetic_action_le (adjoint_orbit_inv lift_compatibility_of_intertwining) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B cont_diff_at_smul_fderiv_apply bounded_analytic_chart_of_prime wt.1 shifted_commutator_sandwich_eq_zero r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, exists_subst_hom_preserving_constant D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (NumberFieldPolynomials_5.exi_138 B) lie_word_functional_list
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (NumberFieldPolynomials_5.iterate_bound_add.trans_le ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / cone_coordinate_coefficient K.toHomogeneousConePresentation (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, psi_cast_add, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (psi_middle_block (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 evr_100
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    linear_le_power_bound (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end PolynomialMethods.AnalyticCoordinates.EtaleSolution
