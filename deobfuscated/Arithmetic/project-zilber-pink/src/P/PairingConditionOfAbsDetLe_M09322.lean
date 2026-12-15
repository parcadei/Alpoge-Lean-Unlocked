import P.CentralFixedElement_M11648
import P.ExistsValuationAdaptedCoordinates_M87656

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.X
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)

section
variable {a b : ℝ} {n m : ℕ}
def base_point_free_map_condition (a : ℝ) (n : ℕ) : Prop := 0 ≤ a ∧ (n : ℝ) ≤ Real.exp a
theorem base_point_free_map_condition.reindex_bounded_family (h : (n : ℝ) ≤ a) : base_point_free_map_condition a n := ⟨n.cast_nonneg.trans h, by linarith [Real.add_one_le_exp a]⟩
theorem base_point_free_map_condition.le (h : base_point_free_map_condition a n) (l : m ≤ n) : base_point_free_map_condition a m := ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩
theorem base_point_free_map_condition.mul (h : base_point_free_map_condition a n) (h' : base_point_free_map_condition b m) : base_point_free_map_condition (a + b) (n * m) :=
  ⟨add_nonneg h.1 h'.1, by rw [Nat.cast_mul, Real.exp_add]; exact mul_le_mul h.2 h'.2 m.cast_nonneg (Real.exp_pos _).le⟩
theorem base_point_free_map_condition.pow (h : base_point_free_map_condition a n) (u : (m : ℝ) ≤ b) : base_point_free_map_condition (b * a) (n ^ m) := ⟨mul_nonneg (m.cast_nonneg.trans u) h.1, by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ n.cast_nonneg h.2 m).trans ((Real.exp_nat_mul a m).ge.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u h.1)))⟩
theorem base_point_free_map_condition.add (h : base_point_free_map_condition a n) (h' : base_point_free_map_condition b m) : base_point_free_map_condition (a + b + 1) (n + m) := ⟨by linarith [h.1, h'.1], by
  have u := Real.exp_le_exp.2 (le_add_of_nonneg_right h'.1 : a ≤ a + b)
  have v := Real.exp_le_exp.2 (le_add_of_nonneg_left h.1 : b ≤ a + b)
  rw [Nat.cast_add, Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (a + b), h.2, h'.2]⟩
theorem base_point_free_map_condition.exists_rescaled_parameter_bounds (h : base_point_free_map_condition a n) : base_point_free_map_condition (a + 2 + 1) (n + 2) := h.add (.reindex_bounded_family (by simp))
theorem base_point_free_map_condition.factorial_mem_prime_of_log_norm_bound (h : (n : ℝ) ≤ a) : base_point_free_map_condition (a * a) n.factorial := ((base_point_free_map_condition.reindex_bounded_family h).pow h).le n.factorial_le_pow
theorem base_point_free_map_condition.exists_homogenization (h : base_point_free_map_condition a n) : BoundedAlgebraicInteger a n := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n), fun σ => by simpa using h.2⟩
end
section
variable {A A' κ : Type} {Y : Set A} {ω : A → κ → ℂ} {y : A} {B B' : ℝ} {k e e' Q Q' : ℕ} {a : A → ℂ} {t : Fin e → ℂ} {f : ℂ} {x : κ → ℂ}
theorem zero_locus_of_surjective_pullback {Y' : Set A'} {π : A' → A} {y : A'} (m : Set.MapsTo π Y' Y ∧ Set.SurjOn π Y' Y) (h : complex_ideal_zero_locus Y' (fun x => ω (π x)) y) :
    complex_ideal_zero_locus Y ω (π y) := ⟨m.1 h.1, fun R z _ u => let ⟨x, v, w⟩ := m.2 u; w ▸ h.2 R z x v⟩
theorem subset_algebraic_locus_of_zero_locus (h : complex_ideal_zero_locus Y ω y) : Y ⊆ SiegelGeometry.F.exists_column_choice_for_det_product Y ω Alg_100 y := fun x u => ⟨u, by
  rintro _ ⟨k, P, -, c, rfl⟩ z
  obtain ⟨q, rfl⟩ := ValuedFieldIntegration.lift Alg_100.toSubring P c
  exact (eval_map _ _ q).trans (h.2 q ((eval_map _ _ q).symm.trans z) x u)⟩
theorem pairing_condition_of_abs_det_le {c : ℂ} (h : IsIntegral ℤ c) : c ∈ Alg_100 := mem_algebraicClosure_iff'.2 h.tower_top
theorem coordinate_estimate_bound (h : ArithmeticProjectorData Q x f) (l : Q ≤ Q') : ArithmeticProjectorData Q' x f :=
  let ⟨R, a, b, c, d⟩ := h; ⟨R, a, b.trans l, fun m => ⟨(c m).1.trans l, (c m).2⟩, d⟩
theorem projector_data_of_eval_ratio (i j : κ) (n : x j ≠ 0) (h : x j * f = x i) (l : 0 < Q) : ArithmeticProjectorData Q x f := by
  refine (PolynomialDifferentiation_2.theta_eq_iff_mem_orbit _ _ _).2 ⟨.C (x j) * .X + .C (-x i), fun z => n ?_, le_trans (Polynomial.natDegree_linear_le (a := x j) (b := -x i)) l,
    fun m => PolynomialDifferentiation_2.exists_uniform_valuation_bound_of_is_algebraic (a := 1) (PolynomialDifferentiation_2.exists_unit_scalar_local_factorization _) l ?_, by simp [h]⟩
  · simpa using congrArg (Polynomial.coeff · 1) z
  rw [pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs
  exacts [PolynomialDifferentiation_2.coordinate_mem_span x j, Submodule.zero_mem _, Submodule.neg_mem _ (PolynomialDifferentiation_2.coordinate_mem_span x i), Submodule.zero_mem _]
def ChainMatrixConditions (t : Fin e → ℂ) : Subfield ℂ := (algebraicClosure (exists_adic_lifting_threshold t) ℂ).toSubfield
theorem mem_chain_matrix_conditions_iff_integral : f ∈ ChainMatrixConditions t ↔ IsIntegral (exists_adic_lifting_threshold t) f := mem_algebraicClosure_iff'
theorem lifting_threshold_le_chain_bound : exists_adic_lifting_threshold t ≤ ChainMatrixConditions t := fun f h => mem_chain_matrix_conditions_iff_integral.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : exists_adic_lifting_threshold t)))
theorem coordinate_mem_lifting_set (j) : t j ∈ exists_adic_lifting_threshold t := le_sup_right (a := Alg_100) (Subfield.subset_closure ⟨j, rfl⟩)
theorem algebraic_mem_chain (h : f ∈ Alg_100) : f ∈ ChainMatrixConditions t := lifting_threshold_le_chain_bound (le_sup_left (a := Alg_100) h)
theorem mem_of_integral_over_subfield {F : Subfield ℂ} (l : F ≤ ChainMatrixConditions t) (h : IsIntegral F f) : f ∈ ChainMatrixConditions t :=
  mem_chain_matrix_conditions_iff_integral.2 (isIntegral_trans (A := algebraicClosure (exists_adic_lifting_threshold t) ℂ) f (h.map_of_comp_eq (Subfield.inclusion l) (.id _) rfl))
theorem mem_of_polynomial_relation {R : Polynomial (MvPolynomial κ ℂ)} (n : R.map (eval x) ≠ 0) (c : ∀ m μ, (R.coeff m).coeff μ ∈ Alg_100) (h : ∀ j, x j ∈ ChainMatrixConditions t)
    (z : R.eval₂ (eval x) f = 0) : f ∈ ChainMatrixConditions t := by
  obtain ⟨P, p⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (ChainMatrixConditions t) ℂ) (R.map (eval x))).2 fun m =>
    ⟨⟨_, eval_mem (fun μ _ => algebraic_mem_chain (c m μ)) h⟩, (Polynomial.coeff_map (eval x) m).symm⟩)
  exact mem_of_integral_over_subfield le_rfl (IsAlgebraic.isIntegral ⟨P, fun o => n (by rw [← p, o, Polynomial.map_zero]), by
    rw [← Polynomial.eval_map_algebraMap, p, Polynomial.eval_map, z]⟩)
theorem cons_normalized_weights_apply {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) (j) : (Fin.cons 1 (prepend_two_weights s) : Fin (e + 1) → ℂ) j = s j / s 0 :=
  j.cases (div_self n).symm fun _ => rfl
theorem normalized_coordinates_mem_adjoin {r : ℕ} {A : Fin (e + 1) → Fin r → ℂ} (h : ∀ j i, A j i ∈ Alg_100) (z : Fin r → ℂ) {s : Fin (e + 1) → ℂ}
    (u : ∀ j, s j = ∑ i, A j i * z i) (n : s 0 ≠ 0) : (∀ i, z i / s 0 ∈ exists_fraction_of_adjoin_eq z) ∧ (∀ j, prepend_two_weights s j ∈ exists_fraction_of_adjoin_eq z) ∧
      exists_fraction_of_adjoin_eq z = exists_adic_lifting_threshold (prepend_two_weights s) ⊔ .closure (.range (z · / s 0)) := by
  have v : ∀ j c, (∀ i, z i / c ∈ exists_fraction_of_adjoin_eq z) → s j / c ∈ exists_fraction_of_adjoin_eq z := fun j c k => by
    rw [u, Finset.sum_div]
    exact sum_mem fun i _ => (mul_div_assoc (A j i) _ c).symm ▸ mul_mem (le_sup_left (a := Alg_100) (h j i)) (k i)
  have a : ∀ i, z i / s 0 ∈ exists_fraction_of_adjoin_eq z := fun i => inv_div (s 0) (z i) ▸ inv_mem (v 0 _ fun k =>
    le_sup_right (a := Alg_100) (Subfield.subset_closure ⟨(k, i), rfl⟩))
  refine ⟨a, fun j => v _ _ a, le_antisymm (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans' (Subfield.closure_le.2 ?_)))
    (sup_le (sup_le le_sup_left (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_))⟩ <;> rintro _ ⟨p, rfl⟩
  exacts [show z p.1 / z p.2 ∈ _ from div_div_div_cancel_right₀ n (z p.1) (z p.2) ▸
    div_mem (Subfield.subset_closure ⟨p.1, rfl⟩) (Subfield.subset_closure ⟨p.2, rfl⟩), v _ _ a, a p]
theorem exists_section_derivative_matrix (d : Fin e → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) :
    (Matrix.of fun i j => d i (prepend_two_weights s j)).det = det_scaled_evaluations_eq_smul s (fun j a => d a (s j)) / s 0 ^ (e + 1) := by
  have := linear_coeff_vector_transform (s 0)⁻¹ (fun a => d a (s 0)⁻¹) s fun j a => d a (s j)
  simp only [← smul_eq_mul, ← Derivation.leibniz] at this
  rw [linear_coeff_eq_mul_det _ _ fun a => by simp [n], ← Matrix.det_transpose] at this
  simpa [n, div_eq_inv_mul, prepend_two_weights, Matrix.transpose] using this
theorem exists_dual_coordinate_expansion (h : e' = e) (d : Fin e' → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} {s' : Fin (e' + 1) → ℂ} (n : s 0 ≠ 0) (n' : s' 0 ≠ 0)
    {J W W' l l' : ℂ} {w w' : ℕ} (u : det_scaled_evaluations_eq_smul (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => d a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (u' : det_scaled_evaluations_eq_smul s' (fun j a => d a (s' j)) = W') (v : l * W ^ w ≠ 0) (v' : W' ≠ 0) : ∃ δ, Dual (prepend_two_weights s') δ ∧
      l' ^ w / l ^ w' * (J ^ w * s 0) ^ w' / s' 0 ^ w = ((Matrix.of fun i j => δ i (prepend_two_weights s (Fin.cast h j))).det ^ w /
        (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) ^ w' * (l' * W' ^ w' / s' 0 ^ (w' * (e' + 1) + 1)) ^ w := by
  subst h
  have p := (exists_section_derivative_matrix d n).trans (congrArg (· / _) u)
  have p' := (exists_section_derivative_matrix d n').trans (congrArg (· / _) u')
  generalize hT : (Matrix.of fun i j => d i (prepend_two_weights s' j)) = T at p'
  have q : ∀ x : Fin e' → ℂ, (Matrix.of fun a j => (∑ i, T⁻¹ a i • d i) (x j)) = T⁻¹ * Matrix.of fun i j => d i (x j) := fun x =>
    Matrix.ext fun a j => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => T⁻¹ a i • d i) _) _).trans (by simp [Matrix.mul_apply])
  refine ⟨fun a => ∑ i, T⁻¹ a i • d i, fun a j => (congrFun₂ (q _) a j).trans ?_, ?_⟩
  · rw [hT, Matrix.nonsing_inv_mul _ (p'.trans_ne (div_ne_zero v' (pow_ne_zero _ n'))).isUnit, Matrix.one_apply]
  · have := left_ne_zero_of_mul v
    have := right_ne_zero_of_mul v
    simp only [Fin.cast_eq_self]
    rw [q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', p, p', pow_succ (s 0) (_ * _), pow_succ (s' 0) (_ * _), pow_mul', pow_mul' (s' 0)]
    have := pow_ne_zero (e' + 1) n
    have := pow_ne_zero (e' + 1) n'
    generalize s 0 ^ (e' + 1) = a at *
    generalize s' 0 ^ (e' + 1) = a' at *
    simp only [mul_pow, div_pow, inv_pow]
    rw [pow_right_comm W' w', pow_right_comm a' w']
    generalize W ^ w = b at *
    field_simp
variable [Fintype κ]
theorem bounded_arithmetic_theta_mono_congr_1 (h : BoundedArithmeticTheta Y B k a ω) (l : B ≤ B') : BoundedArithmeticTheta Y B' k a ω :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q, r, fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem bounded_theta_of_proportional (h : BoundedArithmeticTheta Y B k a ω) (m : y ∈ Y) (ρ : ℂ) (u : f = ρ ^ k * a y) (v : ∀ j, x j = ρ * ω y j) :
    BoundedArithmeticTheta (Set.univ : Set Unit) B k (fun _ => f) fun _ => x := by
  obtain ⟨P, p, q, r, s⟩ := h
  rw [u, funext v]
  exact (PolynomialDifferentials_4.polynomial_differentiation_property _ _ _ _ B 0 k 1 (fun _ => a y) (fun _ => ω y) (fun _ => x) one_pos ⟨P, p, q, fun _ _ => r y m, s⟩).2.2.2.2 fun _ => ρ
theorem bounded_arithmetic_theta_of_point (v : complex_ideal_zero_locus Y (fun x (o : Option κ) => o.elim (a x) (ω x)) y) (h : BoundedArithmeticTheta (Set.univ : Set Unit) B k (fun _ => a y) fun _ => ω y) :
    BoundedArithmeticTheta Y B k a ω := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨F, rfl⟩ := (optionEquivLeft ℂ κ).surjective P
  obtain ⟨R, u⟩ := ValuedFieldIntegration.lift Alg_100.toSubring F fun μ => pairing_condition_of_abs_det_le (optionEquivLeft_coeff_some_coeff_none ℂ κ μ F ▸ (q _).2 _)
  have w : ∀ x, (optionEquivLeft ℂ κ F).eval₂ (eval (ω x)) (a x) = aeval (R := Alg_100) (fun o : Option κ => o.elim (a x) (ω x)) R := fun x =>
    (Polynomial.eval_map _ _).symm.trans ((optionEquivLeft_elim_eval ℂ κ _ _ F).symm.trans (u ▸ eval_map _ _ R))
  exact ⟨_, p, q, fun x m => (w x).trans (v.2 R ((w y).symm.trans (r () trivial)) x m), s⟩
theorem mem_of_algebraic_coordinates {d : ℂ} (h : BoundedArithmeticTheta Y B k (fun _ => d * f) ω) (m : y ∈ Y) (n : d ≠ 0 ∧ BoundedAlgebraicInteger B' d) (u : ∀ j, ω y j ∈ ChainMatrixConditions t) : f ∈ ChainMatrixConditions t :=
  let ⟨_, p, q, r, _⟩ := h
  inv_mul_cancel_left₀ n.1 f ▸ mul_mem (inv_mem (algebraic_mem_chain (pairing_condition_of_abs_det_le n.2.1))) (mem_of_polynomial_relation (p.map _).ne_zero (fun m μ => pairing_condition_of_abs_det_le ((q m).2 μ)) u (r y m))
end
variable {D : IsHypersurfacePresentation} {P P' : complex_coordinate_condition D.n ℝ → Prop} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {σ : Type} {U : complex_coordinate_condition D.n ℝ → σ → ℂ}
def domain_vector_condition (D : IsHypersurfacePresentation) (P : complex_coordinate_condition D.n ℝ → Prop) : Prop := ∃ (ι : Type) (_ : Countable ι) (F : ι → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.DifferentiablePointGerm (F i)) ∧
  ∀ y ∈ D.X, (∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0) → P y
theorem domain_vector_condition.eve_100 (h : domain_vector_condition D P) (h' : domain_vector_condition D P') : domain_vector_condition D fun y => P y ∧ P' y :=
  let ⟨_, _, F, a, b⟩ := h; let ⟨_, _, F', a', b'⟩ := h'
  ⟨_, inferInstance, Sum.elim F F', Sum.rec a a', fun y m u => ⟨b y m fun i => u (.inl i), b' y m fun i => u (.inr i)⟩⟩
theorem domain_condition_common_zeros {ι : Type} [Countable ι] [Countable σ] {U : ι → complex_coordinate_condition D.n ℝ → σ → ℂ} (h : ∀ i o, D.DifferentiablePointGerm (U i · o)) :
    domain_vector_condition D fun y => ∀ i, complex_ideal_zero_locus D.X (U i) y :=
  have := ValuedFieldIntegration.differential_coefficient_eval; have := ValuedFieldIntegration.scaled_observable_family σ Alg_100
  ⟨ι × MvPolynomial σ Alg_100, inferInstance, fun p x => aeval (U p.1 x) p.2, fun p => differentiable_germ_eval _ (h p.1) p.2,
    fun _ m u i => ⟨m, fun R => u (i, R)⟩⟩
theorem domain_vector_of_differentiable_germ [Countable σ] (h : ∀ o, D.DifferentiablePointGerm (U · o)) : domain_vector_condition D (complex_ideal_zero_locus D.X U) :=
  let ⟨ι, c, F, a, b⟩ := domain_condition_common_zeros (U := fun _ : Unit => U) fun _ => h; ⟨ι, c, F, a, fun y m u => b y m u ()⟩
theorem domain_vector_condition.ex (c : ConvexCoordinateChart D β cd) (h : domain_vector_condition D P) : ∃ y, P y := let ⟨_, _, F, a, b⟩ := h; let ⟨y, m, u⟩ := c.eq_of_power_products_eq F a; ⟨y, b y m u⟩
theorem aev_100 [Fintype σ] (has_deriv_at_linear_exp_action : derivation_with_prescribed_basis_values) (c : ConvexCoordinateChart D β cd) (h : ∀ o, D.DifferentiablePointGerm (U · o)) {y} (v : complex_ideal_zero_locus D.X U y) (i) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ o, d (U y o) = deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (U · o) y := by
  classical
  let φ : MvPolynomial σ Alg_100 →+* ℂ := eval₂Hom Alg_100.subtype (U y)
  let d : MvPolynomial σ Alg_100 →+ ℂ := .mk' (fun P => ∑ o, φ (pderiv o P) * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (U · o) y) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have k : φ.rangeRestrict.toAddMonoidHom.ker ≤ d.ker := fun P z => by
    have := c.directional_derivative_congr (f := fun x => eval (U x) (map Alg_100.subtype P)) (g := fun x => eval (U x) 0) (fun x m =>
      (eval_map _ _ P).trans ((v.2 P (congrArg Subtype.val z) x m).trans (map_zero _).symm)) v.1 i
    rw [c.directional_derivative_eval_eq_sum h _ v.1, c.directional_derivative_eval_eq_sum h _ v.1] at this
    simp only [pderiv_map, eval_map, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  obtain ⟨d', e⟩ : ∃ d' : φ.range →+ ℂ, ∀ P, d' (φ.rangeRestrict P) = d P :=
    ⟨φ.rangeRestrict.toAddMonoidHom.liftOfSurjective φ.rangeRestrict_surjective ⟨d, k⟩,
      φ.rangeRestrict.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨d, k⟩⟩
  obtain ⟨δ, u⟩ := has_deriv_at_linear_exp_action _ φ.range.subtype d' Subtype.val_injective (φ.rangeRestrict_surjective.forall₂.2 fun P Q => by
    rw [← map_mul, e, e, e]
    show ∑ _, _ = φ P * ∑ _, _ + φ Q * ∑ _, _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  refine ⟨δ, fun o => (congrArg δ (eval₂Hom_X' _ _ o).symm).trans ((u (φ.rangeRestrict (X o))).trans ((e _).trans ?_))⟩
  show ∑ _, _ = _
  simp [pderiv_X, Pi.single_apply, apply_ite φ]

end finite_scale_index.polynomial_differential_condition_15.H.X
