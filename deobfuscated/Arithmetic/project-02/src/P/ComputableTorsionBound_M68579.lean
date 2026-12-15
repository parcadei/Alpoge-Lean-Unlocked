import P.ComputableFieldBoundOfComponents_M83851
import P.EvalWeightedHomogeneousScale_M33319
import P.TorusApproximationOfLinearMaps_M74480
import P.TenVariableDegreeInduction_M07836
import P.ExistsAuxiliaryOfOrbitApproximation_M26832

section

open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Finset ArithmeticAnalysis

private theorem computable_double_range_sum {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2 (by
      fun_prop) (IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2 (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_finite_constructions (he : Computable e) (hC : Computable₂ C) :
    Computable (torsion_iteration_bound e) ∧ Computable (index_count e C) := by
  obtain ⟨N, hN, lie_adjoint_matrix⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * matrix_dimension_bound_1 x.1 :=
    ⟨_, by unfold matrix_dimension_bound_1; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, exists_valuation_witnesses⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = integral_degree_bound_7 x.1 x.2 (N x) :=
    ⟨_, by unfold integral_degree_bound_7; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = galois_matrix_bound x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold galois_matrix_bound polynomial_level_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, eval_sum_smul_basis⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = alternating_expansion_bound (n x) :=
    ⟨_, by unfold alternating_expansion_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, antilinear_part_eq⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = integral_degree_bound_of_estimates e (n x) (s x * d x + 1) :=
    ⟨_, (NumberFieldPolynomials_6.computable_field_bound_of_components he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, map_partial_sum⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2
        (IntegerArithmetic_1.computable_list_range hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, weighted_idempotent_presentation⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = cardinality_bound x.1 (N x) :=
    ⟨_, Computable₂.comp (f := cardinality_bound) (computable_polynomial_complexity.comp computable_field_bound_of_components) .fst hN,
      fun _ => rfl⟩
  refine ⟨IntegerArithmetic_1.computable_mul_3 (.const 2) (IntegerArithmetic_1.computable_factorial_2
    (computable_double_range_sum ?_)), computable_double_range_sum ?_⟩
  · simp only [← lie_adjoint_matrix, ← exists_valuation_witnesses, ← en, galois_matrix_bound_2, ← eval_sum_smul_basis, ← antilinear_part_eq]
    fun_prop
  · simp only [← lie_adjoint_matrix, ← exists_valuation_witnesses, ← en, galois_matrix_bound_1, alternating_expansion_integral_degree_bound, ← eval_sum_smul_basis, ← antilinear_part_eq, ← map_partial_sum, ← weighted_idempotent_presentation]
    fun_prop

attribute [local irreducible] Computable torsion_iteration_bound index_count in
theorem computable_torsion_bound (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (torsionBound_1 e C) := by
  obtain ⟨hr, hB⟩ := computable_finite_constructions he hC
  have hz : Computable logarithmic_error_term := by
    unfold logarithmic_error_term polynomial_level_bound
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := IntegerArithmetic_1.computable_fst_1 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := IntegerArithmetic_1.computable_pointwise_add_2 .fst k
  have a := IntegerArithmetic_1.computable_factorial_2 (hz.comp (IntegerArithmetic_1.computable_pointwise_add_2 t
    (hr.comp t)))
  have p := IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_mul_3 a k) .fst
  have step : Computable fun G => ((pullback_blowup_step e C G)^[G + 1] (1, 1)).2 :=
    IntegerArithmetic_1.computable_snd (IntegerArithmetic_1.computable_iterate_1 (h := pullback_blowup_step e C)
    ((IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 k k) a).pair
      (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_snd .snd)
      (IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_pointwise_add_2 (hB.comp t)
      (IntegerArithmetic_1.computable_mul_3 p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * torsion_growth_bound (x.1 + x.2)) (by
    unfold torsion_growth_bound; fun_prop)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module

theorem exi_125 {t : ℕ} {K : faltings_data} [NumberField K] (A : AbelianVariety_2 K)
    (ht : faltings_bound A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : ComplexTorusAction (8 * faltings_bound A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ torsion_growth_bound t ∧
        {P : faltings_model_data A | IsOfFinAddOrder P ∧ ∀ s : faltings_field_data K,
          s • P = P}.encard ≤ X.nor_100.encard := by
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, π, k⟩ :=
    dedekind_domain_field_condition_2.exists_torsion_uniformization (g := faltings_bound A) (dedekind_domain_field_condition_2.proper_model A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_matrix_and_linear_forms (n := Fin (8 * faltings_bound A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, log_106, -⟩ :=
    IdealMatrices.exi_133 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, complex_phase, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_loc_9582 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := finite_nsmul_kernel arithmetic_geometry_principle_1
    (dedekind_domain_field_condition_2.proper_model A) h_loc_9582
  obtain ⟨L, _, le₂, logarithmic_constant_1, fix⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A))).comp
      (exists_algebraically_closed_lift le₁)) fin
    ((arithmetic_geometry_principle_1 _ (dedekind_domain_field_condition_2.proper_model A) _ h_loc_9582).2.le.trans
      (Nat.pow_le_pow_right h_loc_9582.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((exists_finite_fixing_set fin).imp fun S k γ => k (exists_algebraically_closed_lift le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.lifted_constraint_subspace (le₁.trans le₂) fun γ => lift _ ⟨(fix (exists_algebraically_closed_lift le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, exists_kernel_vector_or_bounded_multiplier, int_109⟩ := mem_normalized_automorphism_of_fixed Y
  choose! a ha using k.exists_theta_mem_mul_with_smul_identity
  refine ⟨_, Z, index_ne_zero_and_le_finrank.1, index_ne_zero_and_le_finrank.2.trans (logarithmic_constant_1.trans (Nat.mul_le_mul_left _ (log_106.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => int_109 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, exists_kernel_vector_or_bounded_multiplier, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open Finset ArithmeticAnalysis

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def field_degree_condition_of_torsion_bound : Prop :=
  ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ g d, field_degree_condition_1 g d (torsionBound_1 e C g d)

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

theorem ComplexTorusAction.exists_factorial_multiple_representation {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : ComplexTorusAction g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.valuation_subrings_agree_at r) :
    ∃ p, X.LinearPeriodAction p (logarithmic_error_term t).factorial ∧
      ∀ y ∈ X.nor_100, ∃ a, (logarithmic_error_term t).factorial • y = (p a : matrix_parameter_space (Fin g)) := by
  unfold logarithmic_error_term
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.period_subgroup_2 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.period_subgroup_2 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.period_subgroup_2 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := finite_matrix_identity g (2 * (r * k)) X.Ω H
    {G | Wei_100 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.exi_130
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.weighted_frame_of_homogeneous_eval hF).eval_weighted_homogeneous_scale r₀).exists_derivative_of_vanishing X.exi_130 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show polynomial_level_bound g (2 * (r * k)) ^ 2 ≤
      polynomial_level_bound t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold polynomial_level_bound
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (polynomial_level_bound t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (polynomial_level_bound t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.polynomial_index_subgroup) : a ∈ X.index_lattice (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.index_lattice (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.index_lattice (r ^ 2)) :
    ∃ l, (c : ℝ) • (geometric_differential a - e (geometric_differential a)) = (k : ℝ) • period_lattice_vector l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.reindex_mem_iff_mem_lattice.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, period_lattice_vector_zsmul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_outside_lattice_span (e := e) fun l => by
    obtain ⟨a, ha⟩ := exists_differential_of_admissible_periods (period_lattice_vector_condition l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (mem_period_kernel_iff.2 ⟨l, ha⟩)))
    rw [show geometric_differential (k • a) = k • geometric_differential a from map_nsmul matrix_to_period k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.index_lattice (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := exists_differential_of_admissible_periods (period_lattice_vector_condition l)
    convert X.exponent b (mem_period_kernel_iff.2 ⟨l, hb⟩) using 1
    refine geometric_differential_injective ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrix_to_period c _).trans (((congrArg _ (map_sub matrix_to_period _ _)).trans hl).trans
      (map_nsmul matrix_to_period k b).symm)
  replace range (a) : p a ∈ X.index_lattice (r ^ 2) := by
    rw [← X.reindex_mem_iff_mem_lattice, ← mem, hp, ← map_smul]
    exact range _
  have sym_reindex_eq_substitution (a b : matrix_parameter_space (Fin g)) :
    real_pairing (geometric_differential a) (geometric_differential b) = matrix_parameter_pairing a b := by
      simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => geometric_differential_injective ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_reindex_eq_substitution, ← sym_reindex_eq_substitution, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanishes_on_chain X.exi_130 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.action_mem_index_lattice r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end NumberFieldEmbeddings_1

end
