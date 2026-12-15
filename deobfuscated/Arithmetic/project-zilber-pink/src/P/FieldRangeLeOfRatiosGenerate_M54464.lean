import Mathlib
import P.MonotoneScaleOperatorEstimate_M15531
import P.ModularMatrixRegularity_M82619

set_option autoImplicit false

namespace PolynomialMatrix_4.analytic_function_continuity_condition

open ContinuousDifferentiability_1.K ContinuousDifferentiability_1.K.ContinuousDerivative_3 ContinuousDifferentiability_1.K.DifferentialContinuity_1 ContinuousDifferentiability_1.K.ContinuousDifferentials Set Module Function
open LinearApproximation (Mie_100 W pull WeightedIrreducibilityBounds)

noncomputable def field_range_le_of_ratios_generate (t : Bool) : ℂ →L[ℝ] ℝ := cond t Complex.imCLM Complex.reCLM

theorem dyadic_tail_sum_le_sq (t : Bool) (z : ℂ) : ‖field_range_le_of_ratios_generate t z‖ ≤ ‖z‖ := by
  cases t; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

variable {n : ℕ} {r : Type}

noncomputable def θ : (Fin n → Matrix r r ℂ) ≃ₗ[ℝ] (Fin n × r × r × Bool → ℝ) where
  toFun A q := field_range_le_of_ratios_generate q.2.2.2 (A q.1 q.2.1 q.2.2.1)
  map_add' A B := funext fun q => map_add (field_range_le_of_ratios_generate q.2.2.2) _ _
  map_smul' c A := funext fun q => map_smul (field_range_le_of_ratios_generate q.2.2.2) c _
  invFun v i := Matrix.of fun a a' => ⟨v (i, a, a', false), v (i, a, a', true)⟩
  left_inv _ := rfl
  right_inv v := funext fun ⟨_, _, _, t⟩ => by cases t <;> rfl

variable [Fintype r]

theorem norm_theta_le_of_entry_bound {A : Fin n → Matrix r r ℂ} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ i a a', ‖A i a a'‖ ≤ t) : ‖θ A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg h0).2 fun _ => (dyadic_tail_sum_le_sq _ _).trans (h _ _ _)

theorem exists_bounded_matrix_multiplication {y : ℝ} (hy : 4 * Fintype.card r ≤ y) :
    ∃ m : (Fin n × r × r × Bool → ℝ) →L[ℝ] (Fin n × r × r × Bool → ℝ) →L[ℝ] Fin n × r × r × Bool → ℝ,
      (∀ A B, m (θ A) (θ B) = θ (A * B)) ∧ ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖ := by
  have s : ∀ (u : Fin n × r × r × Bool → ℝ) i a a', ‖θ.symm u i a a'‖ ≤ 2 * ‖u‖ := fun u i a a' =>
    (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (norm_le_pi_norm u _) (norm_le_pi_norm u _)).trans (two_mul _).ge)
  have b : ∀ u v : Fin n × r × r × Bool → ℝ, ‖θ (θ.symm u * θ.symm v)‖ ≤ y * ‖u‖ * ‖v‖ := fun u v =>
    le_trans (norm_theta_le_of_entry_bound (t := 4 * Fintype.card r * ‖u‖ * ‖v‖) (by positivity) fun i a a' => by
      rw [Pi.mul_apply, Matrix.mul_apply]
      refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (s u i a k) (s v i k a')).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring) (by gcongr)
  exact ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => θ (θ.symm u * θ.symm v))
    (fun _ _ _ => by rw [map_add, add_mul, map_add]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add]) fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul]) y b,
    fun _ _ => rfl, b⟩

theorem lie_word_bound_of_extension : intermediate_field_elimination_condition_1 := by
  intro I _ _ L L' c b r μ _ _ _ G G' Ω ψ hb hc h hL hr hμ product_coordinate_model_of_automorphic_norm h_arg_7639 bounded_relation_complexity_comp bG h_arg_13148 norm_sq_mul_pow_le_sum_of_squares hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := transpose_mul_form_eq_form_mul (hb.trans h1)
  have exi_138 : ContinuousDifferentiability_1.ContainsSpecialLinear_1 (2 ^ S) := Nat.pow_le_pow_right (n := 2) two_pos (hb.trans h1)
  have e1 : ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images (c + 4) S = ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images (c + 2 + 1) (2 ^ S) := (ContinuousDifferentiability_1.map_polynomial_map (c + 3) 1 S).symm
  generalize 2 ^ S = y at a exi_138 e1
  have s : S * (S * (S * 2)) + S * S + 4 * S ≤ y := by
    nlinarith [show S ^ 4 = S * (S * (S * S)) by ring, Nat.mul_le_mul_right (S * (S * S)) (hb.trans h1),
      Nat.mul_le_mul_right (S * S) (hb.trans h1), Nat.mul_le_mul_right S (hb.trans h1)]
  have h_loc_18709 : (b : ℝ) ≤ y := Nat.cast_le.2 (by omega)
  have witt_pullback := fun f hf => (hL f hf).1
  obtain ⟨m, m1, dot_product_singleton_words⟩ := exists_bounded_matrix_multiplication (n := n) (r := r) (y := y) (by exact_mod_cast (by omega))
  obtain ⟨F, f1, -, map_ring_bifiltration_exp_mul_exp⟩ := embedded_polynomial_family_bound hE witt_pullback (fun p => product_coordinate_model_of_automorphic_norm p.1 p.2) e (fun x => θ fun i => G (x ∘ fun j => e (i, j)))
    (fun i p => ⟨Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (i, p.1, p.2, false)).prod
      (.proj (i, p.1, p.2, true))), fun _ => rfl⟩) hH hP
  have cG : ∀ i a a', ContDiff ℝ 1 fun x : κ → ℝ => G (x ∘ fun j => e (i, j)) a a' := fun i a a' =>
    (product_coordinate_model_of_automorphic_norm a a' 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  have cc : ContDiff ℝ 1 fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j)) :=
    contDiff_pi.2 fun q => (field_range_le_of_ratios_generate q.2.2.2).contDiff.comp (cG _ _ _)
  have bounded_polynomial_projection : ∀ x ζ : κ → ℝ, fderiv ℝ (fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j))) x ζ = θ fun i => Matrix.of
      fun a a' => fderiv ℝ (fun y => G y a a') (x ∘ fun j => e (i, j)) (ζ ∘ fun j => e (i, j)) := fun x ζ => funext fun q => by
    rw [fderiv_apply_coordinate (cc.differentiable one_ne_zero x), HasFDerivAt.fderiv
      (f := fun x : κ → ℝ => θ (fun i => G (x ∘ fun j => e (i, j))) q) ((field_range_le_of_ratios_generate q.2.2.2).hasFDerivAt.comp x
        ((cG q.1 q.2.1 q.2.2.1).differentiable one_ne_zero x).hasFDerivAt)]
    exact congrArg (field_range_le_of_ratios_generate q.2.2.2) (has_fderiv_at_pull (product_coordinate_model_of_automorphic_norm _ _ 1) _ x ζ)
  have u1 : ∀ u, ∃ A, u = θ (n := n) (r := r) A := fun u => ⟨_, (θ.apply_symm_apply u).symm⟩
  refine (monotone_scale_operator_estimate (y := y) (b := fun M => LinearApproximation.exists_ring_maps_with_nilpotent_images c (max M S)) (fun _ _ u => norm_word_sum_le le_rfl (max_le_max_right S u))
    ((normed_group_criterion.1 _ _ b _).1 y (by omega) (controlled_identity_frame (lie_word_list_condition_transport e hL) (by omega))) (refinement_max_limit h witt_pullback e h1 h3) (by omega) (by simp)
    (by omega) ?_ ?_ m (θ 1) (fun u v w => ?_) (fun u => ?_) (fun u => ?_) (norm_theta_le_of_entry_bound zero_le_one fun i a a' => ?_) dot_product_singleton_words _
    (fun x => θ fun i => G' (x ∘ fun j => e (i, j)))
    (fun x ζ => θ fun i => ∑ j, ζ (e (i, j)) • Ω j (x ∘ fun j => e (i, j)))
    (fun (o : Option (Fin n × μ)) x => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) cc.contDiffOn
    (fun ζ => differential_order_of_coordinates fun q => ?_) ?_ (fun x _ => ⟨?_, ?_, norm_theta_le_of_entry_bound y.cast_nonneg fun i a a' => ((bG _).2 a a').1.trans h_loc_18709,
      norm_theta_le_of_entry_bound y.cast_nonneg fun i a a' => ((bG _).2 a a').2.trans h_loc_18709, ?_, fun ζ => ?_, fun ζ => ?_⟩) F
    (differential_order_mono_1 f1 (by omega)) ⟨P, le_rfl, map_ring_bifiltration_exp_mul_exp⟩).trans ?_
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hr.trans h1) (Nat.mul_le_mul_right 2 (hr.trans h1)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · have := Nat.mul_le_mul h3 (hμ.trans h1)
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (u1 u) (And.intro (u1 v) (u1 w))
    rw [m1, m1, m1, m1, mul_assoc]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, mul_one]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, one_mul]
  · rw [Pi.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine .congr (fun x _ => ?_) (generated_degree_finset_sum Finset.univ fun j => generated_degree_const_mul
      ((polynomial_bound_reindex_1 e q.1 (h_arg_7639 j q.2.1 q.2.2.1) (field_range_le_of_ratios_generate q.2.2.2)).mono (by omega)) (ζ (e (q.1, j))))
    exact ((congrArg (field_range_le_of_ratios_generate q.2.2.2) (Matrix.sum_apply _ _ _ _)).trans (map_sum _ _ _)).trans
      (Finset.sum_congr rfl fun j _ => map_smul (field_range_le_of_ratios_generate q.2.2.2) _ _)
  · rintro (_ | w)
    exacts [.mono y.zero_le (.const 0), (lie_word_bound_reindex e w.1 (h_arg_13148 w.2).1).mono (by omega)]
  · exact (m1 _ _).trans (congrArg θ (funext fun i => (bG _).1))
  · exact (m1 _ _).trans (congrArg θ (funext fun i => mul_eq_one_comm.1 (bG _).1))
  · rintro (_ | w)
    exacts [abs_zero.le.trans y.cast_nonneg, ((h_arg_13148 w.2).2 _).trans h_loc_18709]
  · rw [m1]
    refine (bounded_polynomial_projection x ζ).trans (congrArg θ (funext fun i => Matrix.ext fun a a' => ?_))
    rw [Pi.mul_apply, Finset.mul_sum, Matrix.sum_apply]
    refine (continuous_linear_map_eq_coordinate_sum _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_smul_comm, Matrix.smul_apply, ← bounded_relation_complexity_comp]
    rfl
  · obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin n × μ) =>
      |fderiv ℝ (fun x : κ → ℝ => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) x ζ|
    refine ⟨o, (bounded_polynomial_projection x ζ).symm ▸ norm_theta_le_of_entry_bound (by positivity) fun i a a' => (norm_sq_mul_pow_le_sum_of_squares _ _ a a').trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ => (congrArg abs (has_fderiv_at_pull
      ((((LinearApproximation.A.number_field_valuation_condition_holds_10.1 I L b b).2.2.2.2.2.2.2 hL).1 _ (h_arg_13148 l).1).1 1) _ x ζ)).ge.trans (ho (some (i, l))))
      b.cast_nonneg).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul h1 (hμ.trans h1)).trans (by omega))) (abs_nonneg _)
  have frame_residual : 65536 ≤ y := exi_138
  have t1 : (y ^ 12) ^ y ≤ ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 2 y := ContinuousDifferentiability_1.pow_le_next_growth (k := 0) (c := 1) exi_138 (by norm_num)
    (ContinuousDifferentiability_1.up exi_138 (by norm_num) le_rfl) (pow_one _).ge
  have t2 : (y ^ 2) ^ (2 * y + 1) ≤ ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 2 y := ContinuousDifferentiability_1.pow_le_next_growth (k := 0) (c := 2) exi_138 (by norm_num)
    (ContinuousDifferentiability_1.up exi_138 (by norm_num) le_rfl) (show _ ≤ y ^ 2 by nlinarith)
  rw [multilinear_map_list_sum, multilinear_map_list_sum, e1]
  refine ContinuousDifferentiability_1.up (c := 2) exi_138 (by norm_num) ((Nat.mul_le_mul (t1.trans (ContinuousDifferentiability_1.refinement_mono_left (by omega) y))
    ((ContinuousDifferentiability_1.matrix_diff_mono c (max_le t2 (le_trans (by omega) (ContinuousDifferentiability_1.term_le_fibre_bound 2 y)))).trans_eq (ContinuousDifferentiability_1.map_polynomial_map c 2 y))).trans (sq _).ge)

end PolynomialMatrix_4.analytic_function_continuity_condition
