import P.SeparatedBasisData_M52151
import P.ExistsAdditiveBaseChange_M12365
import P.SubIsRelativeDerivationIff_M83381
import P.SpecializationComparison_M72377

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace ArithmeticGeometry_2

open AlgebraicGeometry CategoryTheory

section
variable [Algebra Alg_100 ℂ] {K L : Ground_1}

theorem mem_stabilizer_of_le (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : preserves_edge_data σ L) : σ ∈ Eff_100.bou_100 ((algebraMap Alg_100 ℂ) '' (K : Set Alg_100)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem computable_scaled_size (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : preserves_edge_data σ L) : (σ : ℂ →+* ℂ).comp (exists_valuation_adapted_coordinates K) = exists_valuation_adapted_coordinates K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem additive_point_conjugate_iff {A : w_arith.AbelianHeights_1.AbelianVariety_1 K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (exists_valuation_adapted_coordinates K) = exists_valuation_adapted_coordinates K)
    {P P' : A.poi_100 (exists_valuation_adapted_coordinates K)} : rational_functions_take_values σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem bounded_degree_ramification_estimate (K L : Equ_100) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (Pad_200 K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ Isr_100 w D.factorial → ∀ g, preserves_valuation_subring w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + IdealMatrices.integral_degree_cutoff D : ℕ)) := by
  have r := IdealMatrices.log_discriminant_bound_of_inertia K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + IdealMatrices.integral_degree_cutoff D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem ultrascale_bounds (G D : ℕ) : Fintype.card (FiniteRelationWitnesses (Fin G) 4) * polynomial_level_bound G 4 ≤ geometric_degree_bound G D := by
  simp only [geometric_degree_bound, FiniteRelationWitnesses, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + polynomial_level_bound G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : polynomial_level_bound G 4 ≤ G + polynomial_level_bound G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + polynomial_level_bound G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * polynomial_level_bound G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem twice_fourth_power_le_degree_bound (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * integral_degree_bound_7 G 1 M := by
  unfold integral_degree_bound_7
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {h_le_1636 C' D F₁ F₂ : ℕ} {s transform_generated_degree inst_normalized_inverse_data_linear hgt ln : ℝ} (h_arg_618 : 1 ≤ h_le_1636) (s₀ : 0 ≤ s) (h_arg_1309 : 0 ≤ transform_generated_degree) (h_le_3984 : 0 ≤ inst_normalized_inverse_data_linear)
    (h_le_6417 : inst_normalized_inverse_data_linear ≤ D * (s + transform_generated_degree + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + inst_normalized_inverse_data_linear)) (hn : ln ≤ h_le_1636 * (1 + hgt)) :
    max ln inst_normalized_inverse_data_linear ≤ (h_le_1636 * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + transform_generated_degree) := by
  push_cast at h_le_6417 ⊢
  have h_loc_16682 : (1 : ℝ) ≤ h_le_1636 := Nat.one_le_cast.2 h_arg_618
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + transform_generated_degree)
  have hQ : 1 + inst_normalized_inverse_data_linear ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + transform_generated_degree) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right h_le_3984 |>.trans hQ
  have e : (h_le_1636 : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + transform_generated_degree) = h_le_1636 * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ h_le_1636 * (1 + hgt) := hn
      _ ≤ h_le_1636 * (1 + C' * (1 + inst_normalized_inverse_data_linear)) := by gcongr
      _ ≤ h_le_1636 * ((C' + 1) * (1 + inst_normalized_inverse_data_linear)) := by gcongr; nlinarith
      _ ≤ h_le_1636 * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc inst_normalized_inverse_data_linear ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ h_le_1636 * (C' + 1) * R := by gcongr; linarith

end ArithmeticGeometry_2

open AlgebraicGeometry CategoryTheory ArithmeticGeometry_2 in
theorem subset_chains : geometric_height_condition → torus_retraction_condition → geometric_degree_condition → arithmetic_geometry_condition_30 → height_one_prime_extension_condition_1 → arithmetic_geometry_condition_5 → number_field_extension_condition →
    FieldTuple → separated_basis_arithmetic_scheme_condition := by
  intro principal number_field_prime_1 number_field_geometry kernel inertia h_arg_14067 denom tangent_finrank_eq_trdeg_of_adjoin_eq_top finite_valuation_data M₀ C mono h_loc_3537 theta K _ A S good
    h_arg_7771
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (Alg_100 →+* ℂ) := ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra Alg_100 ℂ := e.toAlgebra
  let B : Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := exists_additive_base_change B (e.comp (algebraMap K Alg_100))
  obtain ⟨m, ⟨aeval_congruence_differentiability_condition⟩⟩ := (number_field_property_holds.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := geometric_matrix_result K B e m aeval_congruence_differentiability_condition.exists_curve_derivation_bound U t u hu
  obtain ⟨X, hX⟩ := dedekind_arithmetic_condition_holds_4 K B e m aeval_congruence_differentiability_condition.exists_curve_derivation_bound U t u hu k Z
  have inf := inertia K B e m aeval_congruence_differentiability_condition.exists_curve_derivation_bound U t u hu k Z X hX
  have affine_product_remainder_le := differential_of_matrix_submodule prime_ideal_condition_holds_2
  have sU := matrix_submodule_implication prime_ideal_condition_holds_2
  have lift := (geometric_matrix_of_submodule_data prime_ideal_condition_holds_2 affine_product_remainder_le sU) K B e m aeval_congruence_differentiability_condition.exists_curve_derivation_bound U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := uniform_dimension_bound M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := number_field_prime_1 _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) h_arg_7771
  have M₀' : M ≠ 0 := mul_ne_zero (h_loc_3537 G) (by positivity)
  have height_ratio_le : 4 * (polynomial_level_bound G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, exists_weighted_homogeneous_monic_relation, h_mem_1646, hzi, h_loc_19729⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, h_linIndep_45⟩ := h_arg_14067 G M L z hzi M₀' height_ratio_le
  set D := finrank ℚ K * integral_degree_bound_7 G 1 M with hD
  obtain ⟨n, n₀, hn, log_height_add_le_of_finrank_le, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' height_ratio_le f D hf exists_weighted_homogeneous_monic_relation
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [h_mem_1646] at hf h_linIndep_45 log_height_add_le_of_finrank_le heq
  have combine_arithmetic_bounds : ∀ w ∉ S, ¬ Isr_100 w D.factorial → ∀ g : compatible_group_actions K, preserves_valuation_subring w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw h_le_1648 g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := DualLieFrames.T.specialization_comparison e g.1
    have h_loc_6927 : σ ∈ Eff_100.bou_100 (e '' (K : Set Alg_100)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have h_loc_21195 : iterated_derivative_bound B w := fun g' ⟨E', hle_121⟩ j P hj hP => by
      let γ : Alg_100 ≃ₐ[ℚ] Alg_100 := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ Alg_100), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := hle_121 y hy
        rwa [pow_one] at this⟩ j P (by simpa [Isr_100] using hj) hP
    have witt_linear_map := (sl.2 ⟨σ, h_loc_6927⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, h_loc_6927⟩ h_loc_21195 hE hσ)
    have map_polynomial_coefficients_2 : D < E.p := by
      by_contra h
      exact h_le_1648 ((sub_is_relative_derivation_iff E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := twice_fourth_power_le_degree_bound G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (h_loc_19729 ⟨σ, h_loc_6927⟩).2 fun y hy => witt_linear_map _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.exi_130.exists_continuous_linear_equiv_uniformization
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.coordinate_pow_eq_sum, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have h_loc_11014 : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : preserves_edge_data σ L) b b', W.paired_label_condition ⟨σ, mem_stabilizer_of_le hKL h⟩ b b' ↔ paired_label_condition (level_four_theta_coordinate W.Ω) σ b b' :=
    fun σ h b b' => number_field_geometry G _ W ⟨σ, mem_stabilizer_of_le hKL h⟩ b b' ((h_loc_19729 ⟨σ, mem_stabilizer_of_le hKL h⟩).1 (mem_stabilizer_of_le le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), FiniteRelationWitnesses (Fin G) 4, inferInstance, inferInstance, G, polynomial_level_bound G 4, n,
    ⟨{ p := level_four_theta_coordinate W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       prime_cast_ne_zero := fun b h => by
         obtain ⟨i, hi⟩ := (complex_subfield _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [h_loc_11014]
         exact hx a
       geometric_compatibility := fun σ h b => (affine_product_remainder_le _ _ _ W ⟨σ, mem_stabilizer_of_le hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       geometric_map_condition := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (complex_matrix_of_submodule_data prime_ideal_condition_holds_2 affine_product_remainder_le sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       differential_action_condition := fun σ h b b' hb => (additive_point_conjugate_iff (computable_scaled_size hKL h)).2
         ((lift.2.2 ⟨σ, mem_stabilizer_of_le hKL h⟩ _ _).1 ((sl.2 ⟨σ, mem_stabilizer_of_le hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       differential_map_condition_1 := fun σ h a a' ha => (iff σ h _ _).1 (number_field_ideal_condition_15.paired_label_condition_map_1 (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, mem_stabilizer_of_le hKL h⟩ _ _).2 (by
           have h₁ := congrArg WittCoordinateLift.derivation_compatibility_of_realizations (hx a)
           have h₂ := congrArg WittCoordinateLift.derivation_compatibility_of_realizations (hx a')
           exact h₂.trans (((additive_point_conjugate_iff (computable_scaled_size hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       integral_matrix_property_3 := log_height_add_le_of_finrank_le
       dependent := h_linIndep_45
       equations := ⟨u₀, l, Φ, heq⟩
       tangent_finrank_eq_trdeg_of_adjoin_eq_top := by
         obtain ⟨b, hb₁, hb₂, h_mem_2249⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top K B e m aeval_congruence_differentiability_condition.exists_curve_derivation_bound U t u hu k Z X G W χ f hX
           (fun a => ⟨_, h_loc_11014 a⟩) hf
         obtain ⟨χ', hχ'⟩ := (finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.2.1 (Z.cover (χ.real b)) h_mem_2249
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (ultrascale_bounds G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have h_le_3984 : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) h_le_3984 (bounded_degree_ramification_estimate K L D S hKL exists_weighted_homogeneous_monic_relation combine_arithmetic_bounds) hh hn

end NumberFieldEmbeddings_1.RelativeForm_1
