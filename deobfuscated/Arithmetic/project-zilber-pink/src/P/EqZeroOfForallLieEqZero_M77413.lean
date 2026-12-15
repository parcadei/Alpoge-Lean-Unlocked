import P.ExistsIntermediateFieldDescent_M99855
import P.ExistsBoundedIndexSpanningFamily_M25899

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.H Polynomial Finset

def odd_box_size_mul_square (k : ℕ) : ℕ := (2 * stable_under_bounded_equations.K k + 1) ^ k * (stable_under_bounded_equations.K k * stable_under_bounded_equations.K k)
def block_matrix_complexity_bound (k : ℕ) : ℕ := (3 * (k * k * (k * (odd_box_size_mul_square k + odd_box_size_mul_square k))) + 1 + 1) * odd_box_size_mul_square k * k
def eq_zero_of_forall_lie_eq_zero (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + block_matrix_complexity_bound (n + 1))
theorem exists_polynomial_gl_curve_of_nilpotent (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → RationalBoxApproximation S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ odd_box_size_mul_square k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := stable_under_bounded_equations.exists_bounded_additive_separator k
  rw [odd_box_size_mul_square]
  generalize stable_under_bounded_equations.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (period_map_absolute_value_bound Subtype.val)
  have mem_range_iff_mul_vec_eq : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ period_map_absolute_value_bound Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((mem_range_iff_mul_vec_eq v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a map_tensor_action_1 b combine_algebra_blocks m c => ?_, fun σ a b => ?_, fun a map_tensor_action_1 b combine_algebra_blocks ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a map_tensor_action_1, hu v b combine_algebra_blocks, hu v _ m, ((mem_range_iff_mul_vec_eq v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [mem_range_iff_mul_vec_eq, mem_range_iff_mul_vec_eq, g.surjective.forall, period_map_absolute_value_bound, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((mem_range_iff_mul_vec_eq v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, map_tensor_action_1⟩ ⟨b, combine_algebra_blocks⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a map_tensor_action_1, h0 b combine_algebra_blocks, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((mem_range_iff_mul_vec_eq v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ map_tensor_action_1, hu _ _ combine_algebra_blocks] at this
    exact h3 this
theorem exists_quartic_duplication_matrix (fx : ThetaLevelHypotheses) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → RationalBoxApproximation S → 0 ∈ S → (∀ b ∈ S, IntegerEigenvalueFiltration b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ block_matrix_complexity_bound k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ IntegerEigenvalueFiltration (W * F b) ∧ IntegerEigenvalueFiltration (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := exists_polynomial_gl_curve_of_nilpotent k
  rw [block_matrix_complexity_bound]
  generalize odd_box_size_mul_square k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (nat_degree_up_le (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have entry_condition : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := finite_prime_condition_of_max_valuation_diff _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (up_ne_of_order_sign m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact up_ne_of_order_sign m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have indexed_series_transform : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine entry_condition (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have triple_sub_one_mul_eq_zero : ∀ c ∈ S, u c ∈ complex_submonoid := fun c m => by
    have := (hS c m).1.mul (is_integral_int_nat_cast s)
    change IntegerEigenvalueFiltration _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => ne_zero_of_mem_complex_submonoid (triple_sub_one_mul_eq_zero c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have projection_eq_of_bracket_eq_zero : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ complex_submonoid := fun d => prod_mem fun c m => pow_mem (triple_sub_one_mul_eq_zero c m) _
  obtain ⟨W, eventually_zero_of_wronskian_eq_zero, hW, coefficient_hom⟩ := exists_equal_norm_filtration_multiplier fx (fun σ => st.witt_filtration_finset_prod σ fun b _ => by rw [map_pow, us]) (integer_eigenvalue_filtration_of_mem (projection_eq_of_bracket_eq_zero fun _ => E)) (ne_zero_of_mem_complex_submonoid (projection_eq_of_bracket_eq_zero _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → IntegerEigenvalueFiltration (W * ∏ c ∈ S, u c ^ d c) := fun d h => coefficient_hom _ (by
    convert integer_eigenvalue_filtration_of_mem (projection_eq_of_bracket_eq_zero fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have fixed_subfield : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, eventually_zero_of_wronskian_eq_zero, ?_, fun σ b => st.witt_filtration_finset_prod σ fun c _ => by rw [map_zpow₀, us, spe_100],
    fun b => ⟨fixed_subfield b, it _ (e1 b), ?_⟩, fun a map_tensor_action_1 b combine_algebra_blocks m => ?_, fun m m0 a map_tensor_action_1 b combine_algebra_blocks h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (translated_subobject_le _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c com_124 => by rw [e2 a map_tensor_action_1 b combine_algebra_blocks m, zpow_add₀ (u0 c com_124)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨map_tensor_action_1, combine_algebra_blocks, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine eq_of_torsion_ratio fx (projection_eq_of_bracket_eq_zero _) (projection_eq_of_bracket_eq_zero _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (fixed_subfield b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c com_124 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c com_124), ← zpow_add₀ (u0 c com_124)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix IsHypersurfacePresentation finite_scale_index.L
theorem exists_aeval_compatible_specialization (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) (D : IsHypersurfacePresentation) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : complex_coordinate_condition D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ eq_zero_of_forall_lie_eq_zero D.n C, RankedValueSpace.EvenAutomorphicFunctionConditions D t θ N := by
  classical
  have hc := exists_quartic_duplication_matrix projection_sum_smul_eq_self (D.n + 1)
  rw [eq_zero_of_forall_lie_eq_zero]
  generalize block_matrix_complexity_bound (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
  have eT : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (ad D.L ℤ t) := by
    ext; simp only [ad, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have specialize_coefficients : quadratic_form_eq_neg_trace ℝ (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show quadratic_form_eq_neg_trace ℝ (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) from ad_base_change ℝ _, ad_mul_vec_eq_neg_swap, e, neg_zero, zero_smul]
  have h := (spectral_condition_of_separable_minpoly (separable_minpoly_ad_of_mul_vec_eq_zero (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : RationalBoxApproximation (insert 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))) := fun σ b => by rw [mem_insert, mem_insert, rational_box_approximation_of_relation σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (polynomial_relation_card_le (A := ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))))
  have z := mem_insert_self 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))
  have hS : ∀ b ∈ insert 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))), IntegerEigenvalueFiltration b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := exists_trace_eigenvector m
    refine ⟨factorial_smul_is_integral (eT ▸ integral_of_integer_matrix _) ev v0, norm_eigenvalue_le_1 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
    rw [sum_mul, Nat.cast_sum, ad_base_change]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) = S at h st cd z hS
  obtain ⟨F, W, eventually_zero_of_wronskian_eq_zero, wronskian_linear_combination_eventually, constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1, dedekind_weierstrass_of_integrality⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den projection_sum_smul_eq_self st (R := C * B) cd one_pos (fun i j => by simpa [eT, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le] using integer_eigenvalue_filtration _) (by simpa using hS)
  have fixed_subfield : F 0 = 1 := mul_left_cancel₀ (joint_observable_filtration 0).1 (by rw [← binary_cubic_value_1 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := exists_polynomial_on_weight_spaces projection_sum_smul_eq_self st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => constraint_indicator_product σ b
  obtain ⟨Q, hQ⟩ := exists_polynomial_on_weight_spaces projection_sum_smul_eq_self st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, constraint_indicator_product]
  simp only [id] at hP hQ
  have ist_101 : aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) Q * aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (joint_observable_filtration b).1]).trans (map_one _))
  have ite_101 := mul_eq_one_comm.1 ist_101
  have hm := bounded_ratio_multiplier_of_joint_hypotheses h fun a map_tensor_action_1 b combine_algebra_blocks m => by rw [hP a map_tensor_action_1, hP b combine_algebra_blocks, hP _ m, binary_cubic_value_1 a map_tensor_action_1 b combine_algebra_blocks m]
  have exists_map_of_commuting_action : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → exists_positive_trace_ratio (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P) *ᵥ y = y := fun P h =>
    (rat_aeval_mul_vec_of_eigenvector specialize_coefficients P).trans (by rw [exi_145 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have exists_continuous_polynomial_divided_difference : ∀ P : ℚ[X], (∀ b ∈ S, IntegerEigenvalueFiltration (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, rat_aeval_mul_vec_of_eigenvector e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 eventually_zero_of_wronskian_eq_zero, (weighted_projectors_mul_inverse D y hy _ hm (det_ne_zero_of_left_inverse ist_101) (exists_map_of_commuting_action P ((hP 0 z).trans fixed_subfield))).1.2.2, _,
    (weighted_projectors_mul_inverse D y hy _ (hm.exi_104 ite_101) (det_ne_zero_of_left_inverse ite_101) (exists_map_of_commuting_action Q (by rw [hQ 0 z, fixed_subfield, inv_one]))).1.2.2, ist_101, ite_101, fun i j =>
    ⟨exists_continuous_polynomial_divided_difference P (fun b m => hP b m ▸ (joint_observable_filtration b).2.1) i j, exists_continuous_polynomial_divided_difference Q (fun b m => hQ b m ▸ (joint_observable_filtration b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl wronskian_linear_combination_eventually).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (translated_subobject_le _ B))
  obtain ⟨G, hG⟩ := exists_polynomial_on_weight_spaces projection_sum_smul_eq_self st (F := id) (dedekind_weierstrass_of_integrality m m0) (fun σ b _ => by rw [map_pow, constraint_indicator_product]) fun _ _ _ => rfl
  have h_loc_16674 : aeval (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P ^ m) G = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b combine_algebra_blocks => by rw [← aeval_algHom_apply, map_pow, hP b combine_algebra_blocks, aeval_X]; exact hG b combine_algebra_blocks).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem h_loc_16674.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← h_loc_16674, polynomial_mul_vec_eigenvector (e.trans (one_smul ℚ a).symm), exi_145 (r := 0) (by simpa [fixed_subfield] using hG 0 z), zero_smul]
  · rw [← map_pow, polynomial_mul_vec_eigenvector (e.trans (zero_smul ℚ a).symm), exi_145 (r := 1) (by simp [hP 0 z, fixed_subfield]), one_smul]

end PolynomialMethods.ArithmeticPolynomial_4
