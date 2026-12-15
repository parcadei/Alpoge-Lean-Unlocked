import Mathlib
import P.ExistsSupportSystem_M16547
import P.ExistsBoundedStabilizerLift_M34019
import P.AnalyticMatrixGermRelation_M48577
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem theta_norm_bounds {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ coordinate_locus X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖coe_div_eq_coeff_div θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖coe_div_eq_coeff_div θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖coe_div_eq_coeff_div θ c₀ 𝒰 T‖ with hR
  have hlo_118 : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖coe_div_eq_coeff_div θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show coe_div_eq_coeff_div θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show coe_div_eq_coeff_div θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) hlo_118.le

theorem bounded_sum_of_polynomial_growth {G : ℕ} {m : Type} [Fintype m] {U : siegel_uniformization_1 G m} {φ : invariant_forms_submodule G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : SublatticeShiftAndTailConditions U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ matrix_point_compatibility := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem analytic_continuation_condition_holds_3 : analytic_continuation_condition_31 := by
  intro combine_algebra_blocks n0 cont_diff_at_transition bracket_map_of_fixed_vector homogeneous_relation_matrix lattice_span_locus_mono invariant_analytic_descent analytic_finite_family_bound analytic_coordinates_of_injective_deriv g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.exists_valuation_comparison_family (co M) | ∀ T ∈ theta_coordinate_value_pow_four_transform g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun adjoint_relation_of_local_coordinates =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨adj_101, szp_100⟩ := h
  obtain ⟨𝒰, h_loc_15676, h𝒰⟩ := exists_support_system ((combine_algebra_blocks g r M c 𝒯 hG).off adjoint_relation_of_local_coordinates adj_101)
  obtain ⟨c₀, hc₀⟩ := h_loc_15676.2 none
  obtain ⟨U, ⟨-, h_mem_2487, hx⟩, hU, int_109⟩ := (lattice_span_locus_mono g r M c 𝒯 hG).2 𝒰 h_loc_15676 _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 := fun v => by rw [h_mem_2487]; rfl
  have hxp : ∀ v, U.x v = coe_div_eq_coeff_div (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have h_loc_3051 : adjoint_relation_of_local_coordinates ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 := ⟨adj_101, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_loc_16502 : ∀ T ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰, scalar_tower_polynomial_comparison T ∈ U.Ω := fun T h => by rwa [hO, sym_of_symmetric h.1.1]
  have eva_108 : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v wed_100 => Finset.prod_ne_zero_iff.1 ((hO v).1 wed_100).2 _ hc₀
  obtain ⟨P, hP⟩ := int_109 ⟨_, h_loc_16502 _ h_loc_3051⟩
  obtain ⟨k, hk⟩ := (lattice_span_locus_mono g r M c 𝒯 hG).1 (none, c₀) (scalar_tower_polynomial_comparison adjoint_relation_of_local_coordinates) (hU.mem _ (h_loc_16502 _ h_loc_3051)) (eva_108 _ (h_loc_16502 _ h_loc_3051))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (scalar_tower_polynomial_comparison adjoint_relation_of_local_coordinates)) := by rw [hx]; exact hk
  obtain ⟨pri_108, -, 𝓗, hH, -, -, co_mul_vec_eq_map_of_real_mul_vec, -⟩ := homogeneous_relation_matrix g r
  let φ : invariant_forms_submodule (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have h_loc_20884 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v wed_100 v' hv' h => by
    have h1 := eva_108 v wed_100
    have h2 := eva_108 v' hv'
    have := hinv _ (hU.mem v wed_100) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have h_analytic_41 := cont_diff_at_transition _ (fun v => f (sym v)) _ pri_108 (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (analytic_at_sym_entry analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v wed_100 => wed_100)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v wed_100 => (h_analytic_41 v (hU.mem v wed_100)).div
    ((((hH _).1 (co_mul_vec_eq_map_of_real_mul_vec M _)).1 v (hU.mem v wed_100)).pow e) (pow_ne_zero _ (eva_108 v wed_100))
  have h_loc_3113 : SublatticeShiftAndTailConditions U φ := bounded_sum_of_polynomial_growth |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v wed_100 => by
    obtain ⟨h1, h2⟩ := theta_norm_bounds hc₀ ((hO v).1 wed_100)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := h_loc_15676.1
    set R := 2 + ‖U.x v‖ with hR
    have h_le_389 : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v wed_100) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (h_le_389.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := h_loc_15676.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (eva_108 v wed_100)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, h_loc_1699⟩ := invariant_analytic_descent _ _ U P (fun p => some (k p)) hP hU.conn
  have h_loc_2392 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ v) = φ v := fun γ hγ v wed_100 =>
    h_loc_20884 v wed_100 _ (U.der_100 γ hγ v wed_100).1 (U.der_100 γ hγ v wed_100).2
  obtain ⟨U', -, h_loc_12475, hx'⟩ := analytic_finite_family_bound _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v wed_100 => analyticAt_pi_iff.2 fun _ => hφ v wed_100.1) fun γ hγ v wed_100 _ => ⟨rfl, funext fun _ => h_loc_2392 γ hγ v wed_100⟩
  have h_loc_10704 : U'.Ω = U.Ω := by rw [h_loc_12475]; simp
  obtain ⟨P', -, hP'⟩ := analytic_coordinates_of_injective_deriv _ _ U' (fun p => .inl (some (k p))) (h_loc_10704 ▸ hU.conn)
    ⟨scalar_tower_polynomial_comparison adjoint_relation_of_local_coordinates, h_loc_10704 ▸ h_loc_16502 _ h_loc_3051, by rw [hx']; exact hk'⟩ (by
      rw [h_loc_10704, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact h_loc_1699 _ (h_loc_16502 _ h_loc_3051) hk' φ hφ h_loc_2392 h_loc_3113)
  rw [h_loc_10704, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (scalar_tower_polynomial_comparison adjoint_relation_of_local_coordinates)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, wed_100, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [h_loc_20884 _ (h_loc_16502 _ h_loc_3051) v wed_100 (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, sym_of_symmetric adj_101.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, h_ne_zero_368⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (scalar_tower_polynomial_comparison adjoint_relation_of_local_coordinates)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, h_loc_3015⟩ := (bracket_map_of_fixed_vector _ _ (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (h_loc_3015 adjoint_relation_of_local_coordinates adj_101).2 ⟨h_loc_3051, by rwa [hq, ← sym_of_symmetric adj_101.1, ← hxp]⟩ (szp_100 Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (h_loc_3015 T hT).1 h1
  rw [hq, ← sym_of_symmetric hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨scalar_tower_polynomial_comparison T, h_loc_16502 T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, sym_of_symmetric hT.1, h0, zero_div]
  rfl

theorem coeff_none_eq_eval {g r : ℕ} (M : ℕ) (T : WittCoordinateLift (g + r)) (c : FiniteRelationWitnesses g M) : co M T (none, c) = number_field_evaluation_estimate M (local_component_lifting T) c := by
  unfold co exists_bounded_rational_witness number_field_evaluation_estimate exists_rational_intertwiner_of_weight_vanishing
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, local_component_lifting]

theorem analytic_derivative_condition_43 : analytic_derivative_constraint := by
  intro good _ combine_algebra_blocks analytic_independence_3 homogeneous_relation_matrix lattice_span_locus_mono h_arg_620 h_arg_742 transport_cartan_weight h_arg_8644 analytic_family_condition_holds analytic_coordinates_of_injective_deriv g
  classical
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := good g
  refine ⟨M₀, first_period_eq, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := h_loc_9611 M hM hd
  obtain ⟨c', h_arg_14064, hG'⟩ := h_loc_9611 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have h_ne_209 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.field_tower_polynomial_criterion.2.1
  let up : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have height_linear_forms_le : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, co_mul_vec_eq_map_of_real_mul_vec, hpure⟩ := homogeneous_relation_matrix g r
  let Ok : Finset (is_admissible_complex_matrix g r (M * M)) × (right_index_finset (g + r) → is_admissible_complex_matrix g r M) × FiniteRelationWitnesses g M × (Fin g → FiniteRelationWitnesses g M) × (Fin r → FiniteRelationWitnesses g M) →
      invariant_forms_submodule (g + r) → Prop := fun i v => (ContainsSpecialLinear_1 h_arg_14064 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co (M * M)) i.1 ∧ (AffineLieDomainMap M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : HomogeneousConePresentation g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_loc_15676, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_le_7921, hU, int_109⟩ := (lattice_span_locus_mono g r _ c' h_arg_14064 hG').2 𝒰 h_loc_15676 _ hc₀
    obtain ⟨𝓜, orbit_height, hinv, h_loc_3113, hM'⟩ := h_arg_620 g r _ c' h_arg_14064 hG' 𝒰 h_loc_15676 _ hc₀ U h_le_7921 hU
    obtain ⟨hΓ, h_mem_2487, hx⟩ := h_le_7921
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co (M * M)) 𝒰 := fun v => by rw [h_mem_2487]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [coe_div_eq_coeff_div, Option.elim, F.exists_intermediate_field_with_indep_generators, height_linear_forms_le]
    have eva_108 : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v wed_100 j hj =>
      height_linear_forms_le _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 wed_100).2 _ hj
    have h_ne_zero_1249 : ∀ v ∈ U.Ω, number_field_evaluation_estimate M (local_component_lifting (sym v)) θ ≠ 0 := fun v wed_100 => coeff_none_eq_eval M _ θ ▸ eva_108 v wed_100 _ hθ
    obtain ⟨P, hP⟩ := int_109 ⟨v1, (hO _).2 hv1.1⟩
    have h_loc_189 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have h_loc_9351 := hinv _ hθ
    simp only [height_linear_forms_le] at h_loc_9351
    obtain ⟨h_loc_11455, -, n, hn, hw⟩ := transport_cartan_weight g r M _ c' h_arg_14064 hG' hM h_ne_209 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_loc_8760, prime_bound_le, hC⟩ := h_arg_8644 _ _ U _ 𝓜 h_loc_189 (AffineLieDomainMap M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := orbit_height _ ((hH _).1 (hpure _ ((analytic_independence_3 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : invariant_forms_submodule (g + r), sym (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) = local_component_lifting (sym v) := fun v =>
              sym_of_symmetric (by rw [local_component_lifting, transpose_submatrix, symmetrization_symmetric])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [AffineLieDomainMap, of_apply, Fin.addCases_left, ← coeff_none_eq_eval, div_eq_mul_inv (lifted_complex_coordinate _ _ _)]
            exact 𝓜.mul_mem h1 h_loc_9351
          · simp only [AffineLieDomainMap, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact constant_mem_function_space _
        · simp only [AffineLieDomainMap, of_apply, Fin.addCases_right]
          exact h_loc_189.aev_100 _ (𝓜.mul_mem (orbit_height _ ((hH _).1 (co_mul_vec_eq_map_of_real_mul_vec M _))) h_loc_9351) _)
      (𝓜.pow_mem h_loc_9351 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := h_loc_11455 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v wed_100 => ⟨hl v (hU.mem v wed_100) (h_ne_zero_1249 v wed_100), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v wed_100)
        have abv_100 := U.valuation_compatibility_holds_2 γ hγ v wed_100
        have h7 := h_ne_zero_1249 v wed_100
        simp only [coeff_none_eq_eval]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_loc_2816 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, prime_bound_le v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (eva_108 v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_loc_2816 v1 ⟨⟨h_loc_15676, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_arg_5067, h_loc_18551, h_le_7729, h_loc_17455⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_14860, differential_control_of_integrality⟩ := analytic_family_condition_holds _ _ U v1 C δ (h_loc_189.ana_103 δ hδ) h_loc_18551
      (hCf ▸ (h_loc_189.alg δ hδ h_loc_8760).mono C.sub) fun γ hγ v wed_100 => ⟨h_loc_8760 γ hγ v (C.sub wed_100), (h_loc_17455 γ hγ).1 v wed_100⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_loc_14860 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_loc_18551]; exact (h_loc_3113 δ hδ).2
    have szp_100 : C'.W = U'.Ω := spe_100.trans e2.symm
    obtain ⟨P', hP'⟩ := analytic_coordinates_of_injective_deriv _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.exists_chart_for_parameter_fiber v1 C'.mem⟩ (szp_100 ▸ C'.exists_polynomial_relation_of_etale)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.admissible_on_group, fun v wed_100 => hU.mem v (hsub wed_100), ?_,
      fun v wed_100 v' hv' h => e1 ▸ hU.sep v (hsub wed_100) v' (hsub hv') (funext fun j => by rw [← h_loc_14860, ← h_loc_14860, h]), hcon⟩,
      ⟨⟨szp_100, finite_prime_condition_of_max_valuation_diff.trans h_arg_5067⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (differential_control_of_integrality a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v wed_100 => ⟨eva_108 v (hsub wed_100) _ hc₀, fun j => (h_loc_14860 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [eval_zero_combination_eq_sq, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.scaled_span_pow_mul_mem
      refine ⟨|K|, fun v wed_100 i j => (hK v (hsub wed_100) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [integral_polynomial_hypothesis_of_aux_conditions]
      exact (h_loc_17455 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v wed_100 => h.2 v (hsub wed_100)⟩
    · rw [integral_polynomial_hypothesis_of_aux_conditions]
      exact (h_loc_3113 _ (h_le_7729 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_loc_18551]
      exact h_loc_2816 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v wed_100 h0 => ?_⟩
  obtain ⟨𝒰, h_loc_15676, h𝒰⟩ := exists_support_system ((combine_algebra_blocks g r _ c' h_arg_14064 hG').off _ wed_100)
  obtain ⟨f, hf⟩ := (lattice_span_locus_mono g r M c 𝒯 hG).1 c₀ v wed_100 h0
  choose k hk using ((combine_algebra_blocks g r M c 𝒯 hG).off _ wed_100).2
  have h2 : sym (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) = local_component_lifting (sym v) := sym_of_symmetric wed_100.2.1
  obtain ⟨y, hy⟩ := (h_arg_742 g M hM h_ne_209).1 (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) (by show sym _ ∈ exi_130 g; rw [h2]; exact wed_100.2)
  rw [h2] at hy
  have h_loc_2816 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_loc_15676, (h𝒰 _).2 (by rwa [height_linear_forms_le]), (h𝒰 _).2 (by rw [height_linear_forms_le]; exact hk none)⟩,
      ⟨wed_100, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (transport_cartan_weight g r M _ c' h_arg_14064 hG' hM h_ne_209 (by rw [sq]) _ y _).2.1 v wed_100 (coeff_none_eq_eval M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_loc_2816⟩, rfl⟩, hX _ v h_loc_2816⟩

end is_admissible_matrix.holds_for_admissible_forms
