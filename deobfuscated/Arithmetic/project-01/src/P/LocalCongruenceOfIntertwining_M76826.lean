import P.AnalyticCompAlongCurve_M73602
import P.AnalyticAtLinearApplyOfLocalSum_M96908

namespace DualLieFrames.T.DifferentiableExtension

open Filter Topology Asymptotics Metric MvPolynomial ComplexArithmetic.K.Adj_101 AnalyticAsymptotics
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def local_congruence_of_intertwining (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem local_congruence_smul (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 → ℂ)
    (b c : ℂ) : local_congruence_of_intertwining d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * local_congruence_of_intertwining d β τ y 1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ => Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [local_congruence_of_intertwining, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem differentiable_on_finset_prod_2 {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem differentiable_on_coordinate_expression {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) : DifferentiableOn ℂ (fun z => local_congruence_of_intertwining d β (τ z) (y z) (b z)) V :=
  ((differentiable_on_finset_prod_2 _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure HolomorphicCoordinatePair (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  exists_finite_valuation_neighborhood : IsOpen A
  exists_finite_valuation_cover_2 : IsCompact D
  differentiable_on : DifferentiableOn ℂ τ A
  exists_gl_of_dyadic_inverse : Differentiable ℂ y
  local_orbit_comparison : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  eve_101 : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def H (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * local_congruence_of_intertwining d β (τ z) (y z) 1

theorem HolomorphicCoordinatePair.bound (h : HolomorphicCoordinatePair A D Λ τ y) : ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K, ‖H τ y d c z‖ ≤ C ^ d * ‖H τ y d c w‖ := by
  choose V b p half_support_integral paired_coordinate_map_2 evr_100 p1 blm_100 def_100 using h.loc
  choose K N K1 exists_symplectic_action_with_shift K2 prime_level_subgroup_1 using fun x => exists_compact_nonvanishing_control_1 (half_support_integral x) (paired_coordinate_map_2 x) (evr_100 x) (blm_100 x x (paired_coordinate_map_2 x))
  obtain ⟨T, -, hT⟩ := h.exists_finite_valuation_cover_2.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (exists_symplectic_action_with_shift x)) ((half_support_integral x).mem_nhds (paired_coordinate_map_2 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (def_100 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := h.local_orbit_comparison z
  obtain ⟨γ, h_mem_1711, h_loc_19751⟩ := h.eve_101 l l1
  obtain ⟨x, x1, deformed_anticommutator⟩ := Set.mem_iUnion₂.1 (hT exists_square_decomposition_of_quartic)
  obtain ⟨K', N', shifted_commutator_sandwich_eq_zero, n1, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_compact_nonvanishing_control_1 ((isOpen_interior.inter (half_support_integral x)).inter h.exists_finite_valuation_neighborhood)
    ⟨deformed_anticommutator, (h_loc_19751 _).1.1 (by simpa using hz)⟩ ((evr_100 x).mono fun _ h => h.1.2) (blm_100 x _ deformed_anticommutator.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((evr_100 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := shifted_commutator_sandwich_eq_zero.exists_bound_of_continuousOn (((evr_100 x).continuousOn.mono
    fun w hw => (mul_106 w hw).1.1.2).inv₀ fun w hw => (mul_106 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (h_mem_1711.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have differentiable_on := h.differentiable_on
  have dp := p1 x
  have exists_gl_of_dyadic_inverse := h.exists_gl_of_dyadic_inverse
  have pulled_back_operator_condition := evr_100 x
  obtain ⟨w, tez_100, twm_100⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection (H τ y d c) (DifferentiableOn.mono (by
    unfold H
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', analytic_tensor_entry, invariant_period_coefficient⟩ := prime_level_subgroup_1 x (fun z => ∑ β, c β * local_congruence_of_intertwining d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (mul_106 w tez_100).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * local_congruence_of_intertwining d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * H τ y d c w := fun w a a' => by
    rw [(def_100 x w a a').2, H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := local_congruence_smul d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : H τ y d c z' = γ (z' - l) ^ d * H τ y d c (z' - l) := by
    rw [H, H, Finset.mul_sum, ← sub_add_cancel z' l, (h_loc_19751 _).2.1, (h_loc_19751 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := local_congruence_smul d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 analytic_tensor_entry, ?_⟩
  rw [e w (mul_106 w tez_100).1.1.2 (mul_106 w tez_100).2, e w' (K2 x w' analytic_tensor_entry).1 (K2 x w' analytic_tensor_entry).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (mul_106 w tez_100).2) _), ← inv_pow,
    ← norm_inv] at invariant_period_coefficient
  have a1 := hM w' analytic_tensor_entry
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w tez_100
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have le_one_sub_inv_mul := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (twm_100.trans (invariant_period_coefficient.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem HolomorphicCoordinatePair.frobenius_lift_approximation (h : HolomorphicCoordinatePair A D Λ τ y) : ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => H τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, H τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h.bound
  obtain ⟨δ, δ0, hδ⟩ := shifted_commutator_sandwich_eq_zero.exists_cthickening_subset_open h.exists_finite_valuation_neighborhood mul_106
  obtain ⟨S, a1, a2, a3⟩ := shifted_commutator_sandwich_eq_zero.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖H τ y d c z‖ ≤ 2 ^ (L * d) * ‖H τ y d c w‖ := by
    choose! N exists_symplectic_action_with_shift C hC using ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    obtain ⟨T, t1, t2⟩ := (shifted_commutator_sandwich_eq_zero.cthickening (r := δ)).elim_nhds_subcover N fun x hx => exists_symplectic_action_with_shift x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, deformed_anticommutator⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z deformed_anticommutator).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans mul_106, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have transfer_definable_iff_from_distinguished_model : DifferentiableOn ℂ (H τ y d c) A := by
    have differentiable_on := h.differentiable_on
    have exists_gl_of_dyadic_inverse := h.exists_gl_of_dyadic_inverse
    unfold H
    fun_prop
  replace hL := hL d c
  clear hC
  generalize H τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := shifted_commutator_sandwich_eq_zero.exists_isMaxOn ⟨k, hk⟩ (transfer_definable_iff_from_distinguished_model.continuousOn.mono mul_106).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 map_zeta_ratio_inv_action)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have symmetric_shear_conjugation : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (transfer_definable_iff_from_distinguished_model.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [symmetric_shear_conjugation, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (determinant_product_equations_of_fintype hk) (by positivity)))
    (by
      simp only [symmetric_shear_conjugation, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [symmetric_shear_conjugation, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := determinant_product_equations_of_fintype hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem HolomorphicCoordinatePair.exists_polynomial_relation_of_finrank_lt (h : HolomorphicCoordinatePair A D Λ τ y) (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.frobenius_lift_approximation
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => exists_eval_sub_eq_sum (fun β x => local_congruence_of_intertwining k β (τ x) (y x) 1) (a := a)
    (fun β => analytic_comp_along_curve h.exists_finite_valuation_neighborhood (by
      have differentiable_on := h.differentiable_on
      have exists_gl_of_dyadic_inverse := h.exists_gl_of_dyadic_inverse
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) → Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have embed_doubled_index : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu frame_residual => ?_⟩
  · simpa [coeff_sum, coeff_monomial, embed_doubled_index.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k frame_residual) ?_
  rw [mul_zero, ← this, H, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, local_congruence_of_intertwining, pow_zero, implies_true, Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ frame_residual (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end DualLieFrames.T.DifferentiableExtension
