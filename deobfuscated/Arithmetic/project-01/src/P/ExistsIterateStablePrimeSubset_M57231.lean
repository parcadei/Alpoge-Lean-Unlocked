import P.AevalPreservesCongruence_M08948
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem symmetrization_equivariant (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (γ : GermExpressionBound g) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) : sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (deriv_eq_sub_base_value g).2.2.2 γ v wed_100
  rw [← fromBlocks_toBlocks (integral_matrix_over_ring ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem continuous_symm_1 : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem fraction_field_image_mono_1 {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : IsFractionFieldImage K c lam) (hc : c ≤ c') : IsFractionFieldImage K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem projective_field_condition_mono_2 {τ : WittCoordinateLift g} {Y Y' : ℝ} (h : projective_point_field_condition τ Y) (hY : Y ≤ Y') : projective_point_field_condition τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem exists_uniform_exponential_scale {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → p i l)
    (h' : ∀ i, ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → p' i l) :
    ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b evr_100 blm_100 def_100 using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (evr_100 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (blm_100 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), def_100 i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem exists_iterate_stable_prime_subset : polynomial_differentiability_condition_2 := by
  intro deriv_eq_sub_base_value _ polynomial_relation_of_analytic_bounds map_one_intertwine_iff two_le_parameter g c₀ d _
  obtain ⟨c1, h1⟩ := polynomial_relation_of_analytic_bounds g c₀
  obtain ⟨c2, h2⟩ := map_one_intertwine_iff g c₀
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := two_le_parameter g c₀
  refine ⟨(c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector => ?_⟩
  obtain ⟨r, y, n, β, eve_101, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector
  refine ⟨r, y, n, β, eve_101, T, hP, fun s hs 𝔥 N v K κ evr_100 blm_100 def_100 => ?_⟩
  by_cases eval2_smul_of_is_homogeneous : projective_point_field_condition (sym (invariant_form_block false s.2.1)) (X ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses) + 2))
  · exact Or.inl eval2_smul_of_is_homogeneous
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have polynomial_condition_6 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + curve_point_vanishing_of_fiber_hypotheses, ¬ projective_point_field_condition (sym (invariant_form_block false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => eval2_smul_of_is_homogeneous (projective_field_condition_mono_2 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ polynomial_condition_6 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ polynomial_condition_6 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + curve_point_vanishing_of_fiber_hypotheses, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ polynomial_condition_6) hc))
  have hN := def_100.trans (Real.exp_le_exp.2 hXY)
  have bounded_field_representation_one : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((exists_uniform_exponential_scale (B := (X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) _ _ (fun i => ?_) fun i => ?_).imp
    fun ScaleDominates h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧ TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates (κ i) b)
    swap
    · exact ⟨1, one_pos, bounded_field_representation_one, fun _ _ _ h => absurd h hb⟩
    by_cases eva_108 : invariant_form_block true s.2.1 = act_on_analytic_coordinates (κ i) (invariant_form_block false s.2.1)
    · exact ⟨1, one_pos, bounded_field_representation_one, fun _ _ _ _ h => absurd eva_108 h⟩
    obtain ⟨b, l1, exists_square_decomposition_of_quartic⟩ := hb
    have hk := symmetrization_equivariant deriv_eq_sub_base_value (κ i) l1.1
    obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (h2 Γ ρ (exists_prime_support_log_norm_le S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ evr_100 blm_100 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (invariant_form_block j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuous_symm_1.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuous_symm_1.tendsto _).comp exists_square_decomposition_of_quartic.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.exists_integral_commutator_expansion i).2 (t * I) (by simpa [matrix_point_compatibility] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ exists_square_decomposition_of_quartic)
      fun h => eva_108 (((deriv_eq_sub_base_value g).2.1 _).1.symm.trans (congrArg scalar_tower_polynomial_comparison h))).resolve_left (hno _ (by omega))
    exact ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (hB _ (by omega)), fun l hl hd _ _ v' => fraction_field_image_mono_1 (polynomial_bound_by_sixth_power l hl hd v') (by nlinarith)⟩
  · by_cases eva_108 : ρ false (T i) = 1
    · exact ⟨1, one_pos, bounded_field_representation_one, fun _ _ _ h => absurd eva_108 h⟩
    obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (h3 Γ ρ (exists_prime_support_log_norm_le S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ evr_100 blm_100 hN (hE i false).1
      eva_108 (hP.exists_universal_support_polynomial i false).1 (hP.exists_universal_support_polynomial i false).2).resolve_left (hno _ (by omega))
    exact ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (hB _ (by omega)), fun l hl hd _ => fraction_field_image_mono_1 (polynomial_bound_by_sixth_power l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) := by gcongr <;> linarith
      _ = _ := by ring

end SiegelGeometry.weighted_degree_sequence_condition
