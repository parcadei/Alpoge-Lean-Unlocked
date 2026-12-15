import P.ExistsUniformValuationConstant_M11620
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex NumberField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
variable {g M : ℕ}

def has_prime_valuation_power_bound (k : Equ_100) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem local_coordinate_bound (M0 : 0 < M) (k : Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M) (y : FiniteRelationWitnesses g M → k) (mixed_anticommutator_eq_scaled_delta : y c₀ = 1)
    (T₀ : Finset (FiniteRelationWitnesses g M)) (hT₀ : finite_witness_condition T₀) (adjoint_relation_of_local_coordinates : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (exists_preimage_of_mem_degree_zero : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (successor_submodule_condition : preserves_tagged_data O σ)
    (c₂ : FiniteRelationWitnesses g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, maximal_valuation_difference k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : FiniteRelationWitnesses g M → Fin A) (c₁ : FiniteRelationWitnesses g M), has_prescribed_valuation_weights_1 k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, has_prime_valuation_power_bound k (y c / y c') A p) := by
  classical
  have : Nonempty (FiniteRelationWitnesses g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have frame_residual : y c' ≠ 0 := fun e => by simpa [e, mixed_anticommutator_eq_scaled_delta] using hc' c₀
  refine ⟨c', frame_residual, ?_⟩
  have pair_condition_1 : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [mixed_anticommutator_eq_scaled_delta]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (adjoint_relation_of_local_coordinates c hc) frame_residual
  obtain ⟨u, hu⟩ : ∃ u : FiniteRelationWitnesses g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at pair_condition_1 mem u0 ⊢
  by_cases good : ∀ b : IntegralLieBracketBasis g, ∃ c, PolynomialListBounds b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := exists_finite_witness_family M0 _ good
    obtain ⟨c₁, homogeneous_relation_matrix⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, successor_submodule_condition, fun _ => rfl, un,
      mem, homogeneous_relation_matrix⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := homogeneous_relation_matrix c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [pair_condition_1]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, h_loc_21154, h_loc_14093, homogeneous_relation_matrix, ord⟩ := eventually_norm_sub_fderiv_le_second_variable _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases exi_138 : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := exi_138
    exact .inr ⟨c, c0, pp, _, π, wp, h_loc_14093, (ha c c0).le.trans (pow_le_pow_right_of_le_one' h_loc_14093.le hc)⟩
  left
  push Not at exi_138
  have pos : ∀ c, PolynomialListBounds b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have complex_linear_part_basis : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, exists_preimage_of_mem_degree_zero⟩ else ⟨a c, exi_138 c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, exists_preimage_of_mem_degree_zero⟩ else ⟨a c, exi_138 c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, h_loc_21154, h_loc_14093, homogeneous_relation_matrix, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (complex_linear_part_basis c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (complex_linear_part_basis c c0).symm
  · exact (ha c c0).trans (congrArg _ (complex_linear_part_basis c c0).symm)

def eventually_eq_chart_transition (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def coordinate_bounds_double_dim (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (eventually_eq_chart_transition q P ^ q * q)
def stable_under_block_det (q P : ℕ) : ℕ := 3 * P * coordinate_bounds_double_dim q P + eventually_eq_chart_transition q P + P

theorem analytic_coordinates_of_denominator_ne_zero {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (entry_condition : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ entry_condition (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem number_field_condition_of_orbit_comparison : theta_valuation_of_lie_and_matrix_hypotheses := by
  intro hC h1 h2 blo_104 hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, exists_uniform_arithmetic_bound_1⟩ := exists_uniform_arithmetic_bound_1 hC hH h1 blo_104 hT lv
  obtain ⟨c2, exists_uniform_valuation_constant_1⟩ := exists_uniform_valuation_constant_1 hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (FiniteRelationWitnesses g M) = q := ⟨_, rfl⟩
  have is_term_of_coordinate_selection : Int_100 (eventually_eq_chart_transition q) := (((Int_100.const 3).mul Int_100.analytic_at_matrix_of).mul (Int_100.const _)).add (Int_100.const 1)
  have residue_comparison_coordinate_transform : Int_100 (coordinate_bounds_double_dim q) := ((Int_100.const q).mul ((Int_100.const _).mul (Int_100.analytic_at_matrix_of.mul (Int_100.const q)))).add
    ((Int_100.const q).mul ((is_term_of_coordinate_selection.pow q).mul (Int_100.const q)))
  have coordinate_components_invariant_1 : Int_100 (stable_under_block_det q) := ((((Int_100.const 3).mul Int_100.analytic_at_matrix_of).mul residue_comparison_coordinate_transform).add is_term_of_coordinate_selection).add Int_100.analytic_at_matrix_of
  obtain ⟨c, hc⟩ := (residue_comparison_coordinate_transform.add (Int_100.const 1)).mul (coordinate_components_invariant_1.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 combine_arithmetic_bounds n0 hy eventually_det_norm_controls_sum hden BinaryPolynomial_1 exists_preimage_of_mem_degree_zero AP hk hN hQ => or_iff_not_imp_left.2 fun exists_bezout_on_zero_locus => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (lie_compatible_of_small_range eventually_det_norm_controls_sum.1)).2.2.2.1 N).1 hden
  have hc' : ((coordinate_bounds_double_dim q P : ℝ) + 1) * (stable_under_block_det q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomial_1
  have PQ : P ≤ stable_under_block_det q P := Nat.le_add_left _ _
  have divisor_section_space_1 : eventually_eq_chart_transition q P ≤ stable_under_block_det q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have has_maximal_galois_displacement : (1 : ℝ) ≤ stable_under_block_det q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < eventually_eq_chart_transition q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have eventually_zero_of_wronskian_eq_zero : (0 : ℝ) ≤ (stable_under_block_det q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (stable_under_block_det q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ coordinate_bounds_double_dim q P * (stable_under_block_det q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (stable_under_block_det q P : ℝ) ^ c1 ≤ (stable_under_block_det q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ has_maximal_galois_displacement (Nat.le_add_right _ _)
  have t2 : (stable_under_block_det q P : ℝ) ^ c2 ≤ (stable_under_block_det q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ has_maximal_galois_displacement (Nat.le_add_left _ _)
  have projection_bound_of_split_quotient : ∀ c, y c ≠ 0 ↔ number_field_evaluation_estimate M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, tangent_minor_cross_identity, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = tangent_minor_cross_identity M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, tangent_minor_cross_identity, tangent_minor_cross_identity, tangent_minor_cross_identity, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, adjoint_relation_of_local_coordinates⟩ : ∃ T₀, finite_witness_condition T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_arg_3353⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.exists_bounded_eliminant_of_invariant_family τ combine_arithmetic_bounds.1
    exact ⟨T, (h_arg_3353 T).1 hT, fun c hc => (projection_bound_of_split_quotient c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := exists_ring_model_of_galois_rat_func (ι := (FiniteRelationWitnesses g M × Finset (FiniteRelationWitnesses g M) × (k →+* ℂ) × FiniteRelationWitnesses g M) ⊕
      (FiniteRelationWitnesses g M × (FiniteRelationWitnesses g M → Fin (eventually_eq_chart_transition q P)) × FiniteRelationWitnesses g M) ⊕ FiniteRelationWitnesses g M × FiniteRelationWitnesses g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ maximal_valuation_difference k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ has_prescribed_valuation_weights_1 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => has_prime_valuation_power_bound k (y i.2 / y i.1) (eventually_eq_chart_transition q P) p))
    (Sum.elim (fun _ => Height.logHeight y / stable_under_block_det q P + (stable_under_block_det q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / stable_under_block_det q P + (stable_under_block_det q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / eventually_eq_chart_transition q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, successor_submodule_condition, c₂, mv⟩ := hQ p hp
      obtain ⟨c', frame_residual, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := local_coordinate_bound (arithmetic_family_pos lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ adjoint_relation_of_local_coordinates _ p A1 pp pM O σ vp successor_submodule_condition c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), frame_residual, h⟩, ⟨.inr (.inl (c', a, c₁)), frame_residual, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((exists_uniform_arithmetic_bound_1 τ k c' _ 𝔥 N (stable_under_block_det q P) v T φ c₁ s _ combine_arithmetic_bounds ((projection_bound_of_split_quotient c').1 (hs p hp).1) (yr c') eventually_det_norm_controls_sum hpr (BinaryPolynomial_1.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => exists_bezout_on_zero_locus (projective_point_field_condition_mono_1 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((exists_uniform_valuation_constant_1 τ k c' _ 𝔥 N (stable_under_block_det q P) v (fun c => a c) c₁ s _ combine_arithmetic_bounds ((projection_bound_of_split_quotient c').1 (hs p hp).1) (yr c') eventually_det_norm_controls_sum hpr
          (BinaryPolynomial_1.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (adjoint_relation_of_local_coordinates c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans divisor_section_space_1) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => exists_bezout_on_zero_locus (projective_point_field_condition_mono_1 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (eventually_eq_chart_transition q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have evr_100 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (eventually_eq_chart_transition q P ^ q * q) : ℕ) : ℝ) ≤ coordinate_bounds_double_dim q P :=
    Nat.cast_le.2 (by unfold coordinate_bounds_double_dim; gcongr)
  have blm_100 := mul_le_mul_of_nonneg_right evr_100 (add_nonneg (div_nonneg h0 (zero_le_one.trans has_maximal_galois_displacement)) eventually_zero_of_wronskian_eq_zero)
  have def_100 := analytic_coordinates_of_denominator_ne_zero (n := coordinate_bounds_double_dim q P) h0 P0 (zero_lt_one.trans_le has_maximal_galois_displacement)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have par_102 := analytic_coordinates_of_denominator_ne_zero (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have auxiliary_height_bound : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 exists_preimage_of_mem_degree_zero) (Nat.cast_le.2 AP)
  have polynomial_matrix_data_1 := div_nonneg h0 P0.le
  linarith
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
