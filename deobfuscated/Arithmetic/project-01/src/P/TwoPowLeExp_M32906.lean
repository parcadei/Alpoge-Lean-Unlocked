import P.BoundedDoubledCoordinates_M38260
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem self_le_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k

theorem exists_exponential_majorant (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ, ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_ne_zero_699 : 0 ≤ W := by positivity
  obtain ⟨c, hc⟩ := exists_pow_bound (W + 2 * M + 1) 1
  refine ⟨c, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have int_109 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ int_109 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ int_109 (Nat.succ_ne_zero _)
  have abv_100 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (abv_100.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]

theorem parametrization_of_weighted_sum : differential_relation_condition_2 := by
  intro deriv_eq_sub_base_value exists_affine_fourth_power_repr polynomial_matrix_data_5 valuation_aeval_eq_one_map ch matrix_submodule_bound_combined prop exists_support_pairing polynomial_differentiation_property_holds mv_polynomial_differential_property g c₀
  obtain ⟨C, hC, hE⟩ := valuation_aeval_eq_one_map g
  obtain ⟨C₃, -, hT⟩ := matrix_submodule_bound_combined g
  obtain ⟨cF, hF⟩ := exists_support_pairing g
  obtain ⟨c₁, h₁⟩ := polynomial_differentiation_property_holds g c₀
  obtain ⟨c₂, h₂⟩ := mv_polynomial_differential_property g
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exists_exponential_majorant ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, ?_⟩
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨h_loc_1991, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, wed_100, szp_100⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb h_loc_1991
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, h_loc_487, 𝔥, N, h_mem_1809, hpr, hN⟩ := szp_100 t₁ ht₁
  have F := D.pro_100
  obtain ⟨h_loc_2816, hc0, -, h_loc_6163, h0⟩ := D.base
  rw [← hc0] at h0
  have h_loc_5334 := F.mem τ₀ h_loc_6163 false
  have hS := F.mem τ hτ false
  have exists_spanning_field_generators : ∀ (t : WittCoordinateLift g) (𝔩 : Lie g), root_coordinate_condition 𝔩 t → lie_subspace_compatible 𝔩 t := fun t 𝔩 h => ((polynomial_matrix_data_5 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_mem_1809, ⟨hpr.1, fun X => ⟨cont_diff_at_complex_linear_apply v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_loc_23163 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h_loc_4741 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_le_exp k').trans (Real.exp_le_exp.2 h_loc_23163)
  have h_loc_12961 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_diff : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have dedekind_valuation : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have submodule_independence : 2 ≤ B := dedekind_valuation.trans (self_le_exp U)
  have split_variable_equiv : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have evr_100 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact self_le_exp C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have blm_100 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact self_le_exp 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have def_100 : has_normalized_inverse_data B v := normalized_inverse_mono wed_100 (Real.exp_le_exp.2 (by nlinarith))
  have blo_104 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ exi_130 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → has_normalized_inverse_data B (complex_of_rooted_direction_system t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine normalized_inverse_mono ((((hE _ h_loc_5334).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ blm_100)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h_loc_4741 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, h_loc_13548⟩ := hF (etale_solution_span_pow v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen submodule_independence (fun γ hγ => by
      have h := (((hE _ h_loc_5334).2.2.2 _ (F.mem _ (F.trace_span_of_paired_scalars γ τ₀ h_loc_6163) false)).2 _ split_variable_equiv (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨normalized_inverse_mono h.1 evr_100, normalized_inverse_mono h.2 evr_100⟩) def_100 τ hτ
    (blo_104 0 (Nat.zero_le _) _ hS (by
      rw [h_loc_487]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_loc_2816 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (exists_spanning_field_generators _ _ h_mem_1809) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_loc_2816).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : arithmeticAction_1 (ρ false γ).1 (τ false) ∈ exi_130 g := F.mem _ (F.trace_span_of_paired_scalars γ τ hτ) false
      have hw : sym (act_on_analytic_coordinates (ρ false γ) (a.β t₁)) = arithmeticAction_1 (ρ false γ).1 (τ false) := by
        rw [act_on_analytic_coordinates, ← h_loc_487, (deriv_eq_sub_base_value g).1 _ hS']
      have hw' : act_on_analytic_coordinates (ρ false γ) (a.β t₁) ∈ weight_submonoid g := by
        change sym _ ∈ exi_130 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_loc_2816 (hΦ p q) hst
        (fun w hw he => ((h_loc_13548 w hw).2 B B submodule_independence (blo_104 k' le_rfl _ hw he)).1 (normalized_inverse_cast_iff.2 def_100) p q)
        (fun z hz => by
          obtain ⟨map_zeta_ratio_inv_action, t, ht, determinant_product_equations_of_fintype, 𝔩, N', unit_equation_ratio_height_le, four_tuple_coordinates, -⟩ := szp_100 z hz
          have h1 := (hT 𝔩 _ N' v (exists_spanning_field_generators _ _ unit_equation_ratio_height_le) four_tuple_coordinates).1
          have h2 := F.mem t ht false
          rw [determinant_product_equations_of_fintype] at h1 h2
          exact ⟨map_zeta_ratio_inv_action, by rw [(h_loc_13548 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((h_loc_13548 _ hw').2 B _ submodule_independence (blo_104 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_mem_1809.1.2.1,
    ((exists_affine_fourth_power_repr g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (exists_spanning_field_generators _ _ h_mem_1809) hpr).2.2.2.1 _ (key τ' hτ'))⟩

end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
