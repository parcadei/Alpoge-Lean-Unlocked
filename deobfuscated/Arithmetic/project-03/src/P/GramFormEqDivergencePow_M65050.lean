import P.ThetaTermTranslate_M75496
import P.ExtendAlgebraicallyIndependentCoordina_M80863
import P.ExistsPhaseOfCongruence_M45004

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem IntegralSymplecticAffineMap.exists_phase_representation (T : IntegralSymplecticAffineMap (Fin g)) : ∃ γ : PhasedCongruenceEquiv (Fin g),
    (∀ a, γ.map a = T.map a + torsion_card_le_degree_pow 2 T.mat_110) ∧ ∀ a, γ.phase a = ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (torsion_card_le_degree_pow n l) = torsion_card_le_degree_pow n l' := fun n l =>
    (T.map_lattice l).imp fun l' e => by rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (torsion_card_le_degree_pow 2 T.mat_110)),
    fun a => ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map a)), fun n a a' => ?_, ⟨T.mat_110, by simp⟩,
    fun a => norm_ex_eq_one _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [congruent_mod_valuation, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.symm_preserves_lattice l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1)]
    generalize T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem eq_of_ratio_field_data {b b' : FiniteRelationWitnesses (Fin g) M} (h : congruent_mod_valuation 1 (field_range_le_of_ratios_generate b) (field_range_le_of_ratios_generate b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier] using congrFun (congrArg Prod.snd hl) i))

theorem period_phase_pow_eq_one (hM : M ≠ 0) (b : FiniteRelationWitnesses (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [AdjointGeneratingTriple.integral_generator_mod_prime, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_lattice_embedding]
  generalize (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem IntegralSymplecticAffineMap.exists_characteristic_phase_action (T : IntegralSymplecticAffineMap (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CharacteristicPhaseAction g M, ∀ Ω W κ, Adj_101 Ω → Adj_101 W → T.symplectic_period_relation Ω W κ → s.PrescribedLocalFactors Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_phase_representation
  have h₁ (b : FiniteRelationWitnesses (Fin g) M) : ∃ (b' : FiniteRelationWitnesses (Fin g) M) (l : _), γ.map (field_range_le_of_ratios_generate b) = field_range_le_of_ratios_generate b' + exists_kernel_vector_or_bounded_multiplier l := by
    obtain ⟨b', l, e⟩ := (((γ.map_relation_iff M _ _).2 (relation_witness_congruent_zero hM dvd_rfl b)).trans
      (γ.map_zero.congruent_of_even_modulus h₂ hM)).projective_sequence_ultrafilter_bound hM
    exact ⟨b', l, by simpa [torsion_card_le_degree_pow, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : congruent_mod_valuation 1 (γ.map (field_range_le_of_ratios_generate b)) (field_range_le_of_ratios_generate (σ b)) := ⟨l b, by simp [hσ, torsion_card_le_degree_pow]⟩
  have h₄ (b : FiniteRelationWitnesses (Fin g) M) : complex_relation_coefficient b ≠ 0 := AdjointGeneratingTriple.ex_pow_succ_ne_zero _
  refine ⟨⟨σ, fun b => complex_relation_coefficient b * γ.phase (field_range_le_of_ratios_generate b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (field_range_le_of_ratios_generate (σ b)) (exists_kernel_vector_or_bounded_multiplier (l b))) /
    complex_relation_coefficient (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ h_mem_2487 hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.exists_congruent_witness hM h₂ (relation_witness_congruent_zero hM dvd_rfl b)
    exact ⟨b', eq_of_ratio_field_data ((h₃ b').symm.trans e)⟩
  · have k (b : FiniteRelationWitnesses (Fin g) M) : complex_relation_coefficient b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, relation_factor_pow_eq_one, one_pow]
    have k' : γ.phase (field_range_le_of_ratios_generate b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, AdjointGeneratingTriple.integral_generator_mod_prime, ← torsion_card_le_degree_pow, γ.phase_pow_eq_one M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, period_phase_pow_eq_one hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.map_relation_iff 4 _ _).1 (hq.trans (γ.map_zero.congruent_of_even_modulus (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ((γ.map_relation_iff 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.transformed_entry_formula h_mem_2487 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, CharacteristicPhaseAction.null, theta_value_factorization h_mem_2487.1, theta_value_factorization hW.1,
      h.2.2, trdeg_of_independent_coordinate_polynomials, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← period_entry_none hW.1, period_entry_translate, period_entry_none hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => period_matrix_entry_1 Ω (field_range_le_of_ratios_generate (f i)) j) = of (fun i j => (κ * (γ.phase (field_range_le_of_ratios_generate (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (field_range_le_of_ratios_generate (σ (f i))) (exists_kernel_vector_or_bounded_multiplier (l (f i)))))) *
          ((of fun i j => period_matrix_entry_1 W (field_range_le_of_ratios_generate (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, period_entry_translate,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, complex_relation_coefficient (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, siegel_divergence_bound h_mem_2487, siegel_divergence_bound hW, period_coordinate_expression, e, det_mul_column,
      det_mul, period_coordinate_expression, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, card_upper_triangular_indices_3, Function.comp_apply, matrix_size_bound_3]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem CharacteristicPhaseAction.gram_form_eq_divergence_pow : ∃ s : CharacteristicPhaseAction g M, s.torsion_phase_transformation ∧ ∀ Ω, s.null Ω = theta_value_at_level M Ω ∧
    s.gram_form_eq_quadratic_of_sum Ω = fun f => derivation_divergence M Ω f ^ 4 := by
  let s : CharacteristicPhaseAction g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = theta_value_at_level M Ω ∧ s.gram_form_eq_quadratic_of_sum Ω = fun f => derivation_divergence M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, s]⟩
  have k (Ω) : s.PrescribedLocalFactors Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω h_mem_2487 => ⟨Ω, h_mem_2487, k Ω⟩, fun Ω h_mem_2487 => ⟨Ω, h_mem_2487, k Ω⟩⟩, h⟩

theorem CharacteristicPhaseAction.exists_phase_composition (r s : CharacteristicPhaseAction g M) :
    ∃ u : CharacteristicPhaseAction g M, ∀ Ω W Z, r.PrescribedLocalFactors Ω W → s.PrescribedLocalFactors W Z → u.PrescribedLocalFactors Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.phase_pow_eq_one, s.phase_pow_eq_one, one_mul], fun χ h => s.perturbed_intersection_bound _ (r.perturbed_intersection_bound χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, CharacteristicPhaseAction.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem SiegelGeneratorStep.exists_orbit_approximation_and_period {W : Matrix (Fin g) (Fin g) ℂ} (s : SiegelGeneratorStep Ω W) :
    ∃ (T : IntegralSymplecticAffineMap (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, Adj_101 Z → Adj_101 (f Z) ∧ (∃ Y, Adj_101 Y ∧ f Y = Z) ∧ ∃ κ, T.symplectic_period_relation Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_translation hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨orbit_approximation_add_symmetric_integral k hS, exists_symmetric_translation_preimage k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_congruence hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨orbit_approximation_unimodular_congruence k hU, exists_congruence_preimage k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, period_matrix_first_pivot_transform i, rfl, fun Z k =>
      ⟨siegel_period_transform k i, period_matrix_transform_surjective k i, _, symplectic_period_transform_1 k i⟩⟩

theorem exists_characteristic_phase_action (hM : M ≠ 0) (h₂ : Even M) (h : Adj_101 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen SiegelGeneratorStep Ω W) : ∃ s : CharacteristicPhaseAction g M, s.torsion_phase_transformation ∧ s.PrescribedLocalFactors Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CharacteristicPhaseAction.gram_form_eq_divergence_pow (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_orbit_approximation_and_period
    obtain ⟨s, hs⟩ := T.exists_characteristic_phase_action hM h₂
    have k (Z) (int_109 : Adj_101 Z) : s.PrescribedLocalFactors Z (f Z) := (hf Z int_109).2.2.elim fun κ => hs _ _ κ int_109 (hf Z int_109).1
    obtain ⟨u, hu⟩ := r.exists_phase_composition s
    refine ⟨u, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, hu _ _ _ r₂ (k _ (adjoint_approximation_of_generator_chain c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z int_109).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end NumberFieldEmbeddings_1
