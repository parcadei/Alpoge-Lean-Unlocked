import P.ExistsMultipleOfEigenvalueMem_M68777

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixAction
open Matrix L
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation)
theorem mem_centralizer_pair_iff {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ smooth_mollifier_commutator_deriv_bound {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem ideal_point_of_conjugate {n N : ℕ} {a a' : growth_subalgebra n} (h : polynomial_ideal_point_set_condition N a.1) (e : ∀ l : IntegralFieldRealization, ∃ κ, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) 1 κ ∧ admissible_polynomial_family_estimate l a' = κ⁻¹ * admissible_polynomial_family_estimate l a * κ) : polynomial_ideal_point_set_condition N a'.1 :=
  (ideal_point_iff_norm_bounds h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (arithmetic_action_invariant p) ((ideal_point_iff_norm_bounds h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem finite_condition_of_coefficients (finite_matrix_condition_of_modular : polynomial_field_descent_condition) (level_presentation_criterion : polynomial_coefficient_condition_5) : scalar_field_extension_condition := fun n => by
  classical
  obtain ⟨c, h0⟩ := finite_matrix_condition_of_modular n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx iterated_directional_deriv => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).norm_bound_operator_action
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ polynomial_ideal_point_set_condition N a.1) ∧ (∀ l ∉ g.T, admissible_polynomial_family_estimate l.1 a ∈ CompactChartedSpace D M l) ∧ ∀ l : g.T, ∃ κ ∈ prime_level_subgroup_1 D.L l.1,
      admissible_polynomial_family_estimate l.1 e.1 = κ⁻¹ * admissible_polynomial_family_estimate l.1 δ * κ ∧ admissible_polynomial_family_estimate l.1 e.2 = κ⁻¹ * admissible_polynomial_family_estimate l.1 w * κ ∧ ↑(κ * admissible_polynomial_family_estimate l.1 a) ∈ 𝒱 l}) hn em (field_tower_polynomial_criterion g) fun e =>
    ⟨fun a ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ => ⟨evr_100, blm_100, def_100, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (mem_congruence_image_iff three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ polynomial_ideal_point_set_condition N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (def_100 a p).1) (inv_mem g1),
        ideal_point_of_conjugate (def_100 a p).2 fun l => ⟨_, arithmetic_action_invariant (normalized_inverse_of_mem (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 evr_100, fun o => blm_100 (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (bounded_linear_family_mono (norm_nonneg _) ((factorial_exp_bound_le_log_sum 3).trans (n1 l p).ge) (factorial_exp_bound_le_log_sum M) (g2 l)) (par_102 l p)
      · obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := auxiliary_height_bound l
        refine ⟨_, mul_mem shifted_commutator_sandwich_eq_zero (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection] <;> group⟩, by
      generalize_proofs
      set S : Set (growth_subalgebra D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * admissible_polynomial_family_estimate l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : rational_transform_condition_1 D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(prime_level_subgroup_1 _ _).mul_mem (shifted_commutator_sandwich_eq_zero l) (inv_mem u1), mem_centralizer_pair_iff.2 ⟨t _ ((mul_106 l).symm.trans mem_subfield_of_algebraic_sequence), t _ ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection l).symm.trans triple_sub_one_mul_eq_zero)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, add_le_mul_add_div⟩ := exists_theta_addition_numerator Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := add_le_mul_add_div ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (rational_image_mem_local_group g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact chart_subgroup_le g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype u u1 mem_subfield_of_algebraic_sequence using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := level_presentation_criterion D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have normalized_inverse_data_of_eval := (ideal_point_iff_norm_bounds m).2 (ideal_point_of_mem_adjoint_orbit g hq)
  have t := fun l => conjugate_mem_compact_chart m (padic_image_mem_group hq.1 _) (normalized_inverse_data_of_eval l) (p2 l)
  have t0 : ∀ l ∉ g.T, admissible_polynomial_family_estimate l.1 (q⁻¹ * (p * q)) ∈ CompactChartedSpace D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * admissible_polynomial_family_estimate l.1 (p * q) ∈ prime_level_subgroup_1 D.L l := fun l h => by
    convert mul_mem (mem_subfield_of_algebraic_sequence l) ((g.lo l).norm_kronecker_eq_mul.1 (mul_mem (s2 l) (chart_subgroup_le g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have exists_alg_equiv_of_fixed_values : ∀ (l : IntegralFieldRealization) a, admissible_polynomial_family_estimate l a * ζ l = ζ l * admissible_polynomial_family_estimate l a →
      admissible_polynomial_family_estimate l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * admissible_polynomial_family_estimate l ρ)⁻¹ * admissible_polynomial_family_estimate l a * ((ζ l)⁻¹ * admissible_polynomial_family_estimate l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l a * ζ l = ζ l * admissible_polynomial_family_estimate l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ polynomial_ideal_point_set_condition N (ρ⁻¹ * a * ρ).1) ∧
      aeval_eq_zero_iff_of_prime_relation (ρ⁻¹ * a * ρ).1 (aeval_eq_zero_iff_of_prime_relation ρ⁻¹.1 x) = aeval_eq_zero_iff_of_prime_relation ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (iterated_directional_deriv a b).1) r1,
    ideal_point_of_conjugate (iterated_directional_deriv a b).2.1 fun l => if h : l ∈ g.T then ⟨_, normalized_inverse_of_mem (t1 l h), exists_alg_equiv_of_fixed_values l a (e l)⟩ else ⟨admissible_polynomial_family_estimate l ρ, by
      simpa [n1 l h] using normalized_inverse_data_mul_2 (normalized_inverse_data_of_eval l) (normalized_inverse_of_mem (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← rational_action_mul, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, rational_action_mul, (iterated_directional_deriv a b).2.2]⟩
  have e1 := fun l => (mem_centralizer_pair_iff.1 (map_zeta_ratio_inv_action l).2).1
  have e2 := fun l => (mem_centralizer_pair_iff.1 (map_zeta_ratio_inv_action l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, exists_alg_equiv_of_fixed_values _ _ (e1 l), exists_alg_equiv_of_fixed_values _ _ (e2 l), ?_⟩⟩, _, action_mem_domain_1 (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← rational_action_mul, ← Units.val_mul]; congr 2; group⟩
  convert determinant_product_equations_of_fintype l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end finite_scale_index.finitary_prime_condition.MatrixAction
