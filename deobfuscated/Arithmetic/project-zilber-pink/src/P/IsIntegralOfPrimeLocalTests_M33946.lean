import P.MapZetaRatioInvAction_M57530

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.log_product_ratio_le_matrix_bound
open finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField Subring
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is)
open valuation_polynomial_data_1.CompatibleLevelOperators (local_inclusion_injective ext_apply_inclusion eval_action rho_mul_apply action_inv_apply total_degree_mul_le_of_add_le total_degree_pow_le_of_mul_le ideal_tuple_condition_action algebra_map_mem_level_zero recursive_coeff_mem_1 weight_eq_monomial weight_polynomial_eval_one hypersurface_adjoint_relation eq_of_agree_on_eigenvectors ThetaLevelHypotheses)
open valuation_matrix_subring (Val)
open admissible_weight (Sig_100)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : complex_coordinate_condition D.n ℝ}

theorem lie_action_mem (o : ProjectiveRealization T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem exists_frame_matrix_solution (o : ProjectiveRealization T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem projection_smul_2 (o : ProjectiveRealization T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem normalized_monomial_smul {k : m.κ} (o : ProjectiveRealization T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, projection_smul_2 o _ _, by rw [valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.eval_chart_coordinate]; simp [n]⟩
variable (t : LocalModelCompatibility o m ε W ψ)
include t
theorem integral_matrix_hypotheses_of_scaling {c : ℂ} (d : T.ideal_tuple_condition j f) (d' : T.ideal_tuple_condition j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.IntegralMatrixHypotheses (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, mem_bottom_fixed_space _, f', mem_bottom_fixed_space _, d, d', n, u, v⟩
theorem monotone_scale_operator_estimate : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.ne_zero_of_order_eq_one (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem polynomial_expression_bound_map_of_monomials (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := monotone_scale_operator_estimate t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (lie_action_mem o x)).1
  have h := h _ (lie_action_mem o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.eval_chart_coordinate, ← r]⟩
theorem eval_ne_zero_iff_theta_ne_zero : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := polynomial_expression_bound_map_of_monomials t x; by simp [h, n]
theorem integral_matrix_hypotheses_eval_div_pow (h : is_compatible_embedding ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.ideal_tuple_condition j f) :
    W.IntegralMatrixHypotheses (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  integral_matrix_hypotheses_of_scaling t d (ideal_tuple_pow (m.map_zeta_ratio_inv_action _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem integral_matrix_hypotheses_eval (h : is_compatible_embedding ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.IntegralMatrixHypotheses (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.transfer_invariant_valuation_predicate f
  rw [map_sum, map_sum]
  exact polynomial_eval_congr_mod_maximal (lie_action_mem o x) _ fun j _ => by simpa only [n, one_pow, div_one] using integral_matrix_hypotheses_eval_div_pow t h (n.trans_ne one_ne_zero) (u j)
theorem eval_coordinate_ne_zero (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.ne_zero_of_order_eq_one x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (eval_eq_residue_of_close (lie_action_mem o x) ⟨_, u (ε k)⟩)
  rw [admissible_weight_valuation_bound_1 t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (inclusion_ne_zero ((exists_nonzero_projective_rank t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, local_inclusion_injective w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem integral_matrix_hypotheses_action {c : ℂ} (u : W.IntegralMatrixHypotheses (o.pr (g • x)) a c) : W.IntegralMatrixHypotheses (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact integral_matrix_hypotheses_of_scaling t (ideal_tuple_condition_action dp) (ideal_tuple_condition_action dq) (by rwa [eval_action, inv_inv]) (equivariant_lift_mul_identity t w g) (by rwa [eval_action, eval_action, inv_inv])
theorem representation_inv_apply (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := exists_valuation_extension_adjoin (ψ a)
  have := equivariant_lift_mul_identity t (equivariant_lift_mul_identity t w g) g⁻¹
  rw [inv_inv, action_inv_apply, action_inv_apply, ← w] at this
  exact inj ψ (mul_right_cancel₀ (inclusion_ne_zero q0) this)
theorem exists_bounded_eliminant_of_invariant_family {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.exists_veronese_factorization
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (eq_of_agree_on_eigenvectors fun x => by
      obtain ⟨c, -, w⟩ := polynomial_expression_bound_map_of_monomials t x
      obtain ⟨b, w'⟩ := h1 x
      rw [trace_one_ne_zero_of_finite_extension] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem transcendence_basis_specialization_step : W.ProjectiveBoxChart o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (fraction_map_ne_zero (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (eval_eq_residue_of_close (lie_action_mem o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (inclusion_ne_zero (fraction_map_ne_zero q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(eval_ne_zero_iff_theta_ne_zero t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, map_zeta_ratio_inv_action t, div_mul_cancel₀ _ (inclusion_ne_zero (fraction_map_ne_zero ((eval_ne_zero_iff_theta_ne_zero t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.IntegralMatrixHypotheses y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => exists_valuation_extension_adjoin (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt hypersurface_adjoint_relation (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, lie_action_mem o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, finite_place_approximation (lie_action_mem o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, integral_matrix_hypotheses_of_scaling t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem isi_100 (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral Alg_100 a := isIntegral_trans (A := integralClosure Alg_100 W.F) a (is_integral_of_subalgebra_inclusion (generated_space_le_of_mem (S := (integralClosure Alg_100 W.F).toSubring)
      (weighted_sum_bound_1 fun c _ => isIntegral_algebraMap) fun l => by simp [LocalEvaluationField.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one Alg_100 a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) (derivation_variable_mem_supported trivial)
  obtain ⟨e, h⟩ := exi_112 t n
  obtain ⟨j, f, p, -, rfl⟩ := level_realization_of_backward_orbit (V := ⊤) t h exists_ne_zero_and_nat_for_all_valuations t.is.1.norm_kronecker_eq_mul u
  exact evaluation_mem_valuation_subring (V := ⊤) t h f (m.lie_span_eq_top (m.sum_smul_div_pow_mem.1 p).1)
omit t
theorem determinant_equations_of_local_bounds : uniform_lie_comparison := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, isi_100 t, transcendence_basis_specialization_step t⟩
  · obtain ⟨x, rfl⟩ := exists_frame_matrix_solution o k
    refine ⟨fun c => integral_matrix_hypotheses_of_scaling t (algebra_map_mem_level_zero c) singleton_weight_matrix_equals_diagonal (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (eval_eq_residue_of_close k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (integral_matrix_hypotheses_of_scaling t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ inclusion_ne_zero (fraction_map_ne_zero p0)))])
      (div_mul_cancel₀ _ p0)).pow_mul_mem_of_span_mul_le
  · obtain ⟨x, rfl⟩ := exists_frame_matrix_solution o k
    obtain ⟨g, rfl⟩ := exists_matrix_representative_of_pullback o h
    rw [← o.eqv]
    exact ⟨fun u => representation_inv_apply t g a ▸ integral_matrix_hypotheses_action t ((inv_smul_smul g x).symm ▸ u), integral_matrix_hypotheses_action t⟩
  · obtain ⟨g, rfl⟩ := exists_matrix_representative_of_pullback o h
    have q : ∀ {e}, is_compatible_embedding ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (ideal_tuple_condition_action (m.map_zeta_ratio_inv_action _)), map_zeta_ratio_inv_action t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := exi_112 t n
      exact q h ▸ error_successor_interlacing (V := ⊤) t h (m.is_integral_over_top _)
    obtain ⟨c, r⟩ := monotone_scale_operator_estimate t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := exi_112 t ((exists_nonzero_projective_rank t).2 (fraction_map_ne_zero n'))
    have a := integral_matrix_hypotheses_eval_div_pow t h' n' (ideal_tuple_condition_action (g := g⁻¹) (m.map_zeta_ratio_inv_action (ε.symm l)))
    have b := integral_matrix_hypotheses_eval_div_pow t h' n' (m.map_zeta_ratio_inv_action (ε.symm l))
    have r' := (r _ (pullback_mem_domain h k)).2 l
    rw [v, valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.eval_chart_coordinate, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', eval_action, inv_inv, r', div_div] at a
    rw [embedding_coordinate_eq t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := exists_matrix_representative_of_pullback o h
    obtain ⟨g', rfl⟩ := exists_matrix_representative_of_pullback o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (inclusion_ne_zero T.denominator_ne_zero_and_spec.1) ?_)⟩
    · rw [← map_mul, adjoint_conjugate_bracket_coordinates t, t.pi, map_zeta_ratio_inv_action t, map_div₀, ext_apply_inclusion, ext_apply_inclusion, mul_inv_rev, rho_mul_apply]; rfl
    · obtain ⟨c, u, w⟩ := signed_level_of_index_bound t.is.1.norm_kronecker_eq_mul k
      rw [← w, ← map_mul, t.symplectic_comparison_of_auxiliary_bounds, t.symplectic_comparison_of_auxiliary_bounds, mul_inv_rev, rho_mul_apply, m.mem_subgroup_space_of_mem_top _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := exists_valuation_extension_adjoin (ψ a)
    obtain ⟨A, v, r⟩ := m.valuation_polynomial_estimate_of_field_hypotheses ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, arithmetic_family_mono_dvd (dvd_mul_left _ _) (mem_arithmetic_family_iff.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := exists_matrix_representative_of_pullback o (exists_intertwining_congruence_element k)
    have := equivariant_lift_mul_identity t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (inclusion_ne_zero q0) this)
  · obtain ⟨x, rfl⟩ := exists_frame_matrix_solution o k
    rw [← eval_ne_zero_iff_theta_ne_zero t]
    refine ⟨fun n => ⟨(exists_nonzero_projective_rank t).2 (fraction_map_ne_zero n), fun a u => ?_⟩, fun n => eval_coordinate_ne_zero t n.1 fun l => n.2 (le_valuation_closure (coordinate_mem_chart l))⟩
    obtain ⟨e, h⟩ := exi_112 t ((exists_nonzero_projective_rank t).2 (fraction_map_ne_zero n))
    obtain ⟨j, f, -, q, rfl⟩ := exists_integral_tuple_lift (V := ⊤) t h u
    exact (integral_matrix_hypotheses_eval_div_pow t h n q).pow_mul_mem_of_span_mul_le
  · obtain ⟨e, h⟩ := exi_112 t n
    obtain ⟨A, L⟩ := exists_signed_level_realization o M
    have l := backward_orbit_realization t.is.1 v L
    let p : ThetaLevelHypotheses A →+* ℂ := η.comp (e.restrict _ _ fun f r => backward_orbit_level_relation (V := ⊤) t h v L f (valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.mem_top_algebra r))
    let y : m.κ → ThetaLevelHypotheses A := fun k => ⟨_, fun g r => m.mem_subgroup_space_of_mem_top k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.tendsto_of_flat_valuation_transfer (m.map_zeta_ratio_inv_action _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.specialize_of_kernel_inclusion (ThetaLevelHypotheses A).val ⟨p, fun b => c _ b (map_algebraic_constant_2 t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((exists_bounded_eliminant_of_invariant_family t k i (ThetaLevelHypotheses A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (embedding_coordinate_eq t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := level_realization_of_backward_orbit (V := ⊤) t h v L w
    exact (r ⟨f, (m.sum_smul_div_pow_mem.1 q).1⟩ : η _ = T.ev x f).symm ▸ integral_matrix_hypotheses_eval t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := exi_112 t n
    obtain ⟨A, L⟩ := exists_signed_level_realization o M
    have l := backward_orbit_realization t.is.1 v L
    have b := backward_orbit_level_relation (V := ⊤) t h v L
    have q : ∀ {y}, W.WittCoordinateLift y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := exists_frame_matrix_solution o p.pow_mul_mem_of_span_mul_le
      obtain ⟨x', r, w⟩ := normalized_monomial_smul o (eval_coordinate_ne_zero t n fun k => p.le (embedding_coordinate_eq t h k ▸ b _ (m.top_bound_le_subgroup_bound l.le (m.coordinate_mem_of_irreducible_chart _ _))))
      exact ⟨x', r, fun f u => (r ▸ integral_matrix_hypotheses_eval t h w f).lift_unique_of_jacobian (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.mem_top_algebra k)).trans (r f (valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.mem_top_algebra k)).symm
    obtain ⟨γ, w, c⟩ := (signed_level_realization_condition L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, matrix_action_eq_arithmetic_action]⟩
  · obtain ⟨x, rfl⟩ := exists_frame_matrix_solution o k
    obtain ⟨g, r, w⟩ := signed_level_of_index_bound t.is.1.norm_kronecker_eq_mul h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, matrix_action_eq_arithmetic_action, u])
    rw [m.free g r x c q, map_one, ← det_bound_one] at w
    exact Units.ext (representation_ext w).symm

end finite_scale_index.extended_lie_algebra.log_product_ratio_le_matrix_bound
