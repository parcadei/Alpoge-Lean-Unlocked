import P.ThetaPeriodValueNeZero_M94179
import P.IntegralConditionOfDvd_M00521

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : IntegralSymplecticAffineMap ν} {κ : ℂ}

theorem IntegralSymplecticAffineMap.symplectic_period_relation.theta_period_translation_1 (h : T.symplectic_period_relation Ω W κ) (c a : period_coordinate_space ν) :
    stable_of_integral_pairing 1 c (theta_value_1 Ω) a =
    κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)) * stable_of_integral_pairing 1
      (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (theta_value_1 W) (T.map a) := by
  rw [stable_of_integral_pairing, h.2.2, stable_of_integral_pairing, stable_of_integral_pairing, map_add, add_assoc, ← T.sym_map,
    real_pairing_add_left, real_pairing_add_right_1]
  simp only [ofReal_one, one_mul, ofReal_add, complex_phase_add]
  ring

theorem det_option_block_eq_det (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem IntegralSymplecticAffineMap.symplectic_period_relation.period_coordinate_translation (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : is_period_matrix Ω)
    (hW : is_period_matrix W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      period_coordinate_2 Ω c = (κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c))) • period_coordinate_2 W
        (T.map c + torsion_card_le_degree_pow 2 T.mat_110) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_block_eq_det A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.theta_period_translation_1 c 0
    simp only [stable_of_integral_pairing, map_zero, zero_add, real_pairing, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, complex_phase_zero, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, period_coordinate_none_1 h_mem_2487.1, period_coordinate_none_1 hW.1, this,
      real_pairing]
  | some j =>
    obtain ⟨P, hP⟩ := h_mem_2487.exists_period_linear_equiv
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := period_coordinate_derivative h_mem_2487 c a
    have h2 := (period_coordinate_derivative hW (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (T.map a)).const_mul
      (κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)))
    simp only [h.theta_period_translation_1 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem IntegralSymplecticAffineMap.extend_algebraically_independent_coordinates (T : IntegralSymplecticAffineMap ν) :
    ∃ γ : PhasedCongruenceEquiv ν, ∀ Ω W κ, is_period_matrix Ω → is_period_matrix W → T.symplectic_period_relation Ω W κ →
      γ.PrescribedLocalFactors Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (torsion_card_le_degree_pow n l) = torsion_card_le_degree_pow n l' := fun n l =>
    (T.map_lattice l).imp fun l' e => by rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (torsion_card_le_degree_pow 2 T.mat_110)),
    fun a => complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map a)), fun n a a' => ?_, ⟨T.mat_110, by
      simp⟩,
    fun a => norm_complex_phase_eq_one _, fun M l _ => ?_⟩, fun Ω W κ h_mem_2487 hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
  · simp only [congruent_mod_valuation, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.symm_preserves_lattice l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, real_pairing_smul_left_1, real_pairing_smul_right_2,
      real_pairing_period_vectors, complex_phase, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1)]
    generalize T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, stable_of_integral_pairing, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.period_coordinate_translation h_mem_2487 hW
    have e : (of fun i j => period_coordinate_2 Ω (A i) j) = of (fun i j =>
      (κ * complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map (A i)))) *
        ((of fun i j => period_coordinate_2 W (T.map (A i) + torsion_card_le_degree_pow 2 T.mat_110) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [period_matrix_factor, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, period_matrix_factor]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem IntegralSymplecticAffineMap.symplectic_period_relation.exists_projective_relation (h : T.symplectic_period_relation Ω W κ) (c : period_coordinate_space ν) :
    ∃ a, ‖theta_value_1 Ω a‖ = ‖κ‖ * ‖theta_value_1 W c‖ := by
  refine ⟨T.map.symm (c - torsion_card_le_degree_pow 2 T.mat_110), ?_⟩
  rw [h.2.2, stable_of_integral_pairing, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    norm_complex_phase_eq_one, one_mul]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem SiegelGeneratorStep.exi_130 (s : SiegelGeneratorStep Ω W) (h : is_period_matrix Ω) : is_period_matrix W := by
  cases s with
  | translate S hS => exact orbit_approximation_add_symmetric_integral h hS
  | rotate U hU => exact orbit_approximation_unimodular_congruence h hU
  | invert i => exact siegel_period_transform h i

theorem theta_norm_add_integral_matrix (h : is_period_matrix Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : period_coordinate_space ν) :
    ∃ a, ‖theta_value_1 (Ω + S.map (↑)) c‖ = ‖theta_value_1 Ω a‖ := by
  obtain ⟨T, hT⟩ := symplectic_period_relation_translation hS
  obtain ⟨a, ha⟩ := (hT Ω h).exists_projective_relation c
  exact ⟨a, by simp [ha]⟩

theorem theta_norm_congruence (h : is_period_matrix Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : period_coordinate_space ν) :
    ∃ a, ‖theta_value_1 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖theta_value_1 Ω a‖ := by
  obtain ⟨T, hT⟩ := symplectic_period_relation_congruence hU
  obtain ⟨a, ha⟩ := (hT Ω h).exists_projective_relation c
  exact ⟨a, by simp [ha]⟩

theorem theta_norm_transform_sq (h : is_period_matrix Ω) (i : ν) (c : period_coordinate_space ν) :
    ∃ a, ‖theta_value_1 (period_matrix_first_pivot_transform i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖theta_value_1 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (symplectic_period_transform_1 h i).exists_projective_relation c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using diagonal_imaginary_part_positive h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_phased_congruence (T : IntegralSymplecticAffineMap ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    is_period_matrix Z → is_period_matrix (f Z))
    (h₂ : ∀ Z, is_period_matrix Z → ∃ Y, is_period_matrix Y ∧ f Y = Z) (h₃ : ∀ Z, is_period_matrix Z →
      ∃ κ, T.symplectic_period_relation Z (f Z) κ) (h : is_period_matrix Ω) :
    ∃ γ : PhasedCongruenceEquiv ν, γ.torsion_phase_transformation ∧ γ.PrescribedLocalFactors Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.extend_algebraically_independent_coordinates
  have k : ∀ Z, is_period_matrix Z → γ.PrescribedLocalFactors Z (f Z) :=
    fun Z int_109 => (h₃ Z int_109).elim fun κ => hγ _ _ κ int_109 (h₁ Z int_109)
  refine ⟨γ, ⟨fun Z int_109 => ⟨_, h₁ Z int_109, k Z int_109⟩, fun Z int_109 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z int_109
  exact ⟨Y, hY, k Y hY⟩

theorem SiegelGeneratorStep.extend_algebraically_independent_coordinates (s : SiegelGeneratorStep Ω W) (h : is_period_matrix Ω) :
    ∃ γ : PhasedCongruenceEquiv ν, γ.torsion_phase_transformation ∧ γ.PrescribedLocalFactors Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_translation hS
    have := exists_phased_congruence T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      orbit_approximation_add_symmetric_integral k hS)
      (fun _ k => exists_symmetric_translation_preimage k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_congruence hU
    have := exists_phased_congruence T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => orbit_approximation_unimodular_congruence k hU) (fun _ k => exists_congruence_preimage k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_phased_congruence _ (fun _ k => siegel_period_transform k i)
      (fun _ k => period_matrix_transform_surjective k i) (fun Z k => ⟨_, symplectic_period_transform_1 k i⟩) h

theorem adjoint_approximation_of_generator_chain (c : Relation.ReflTransGen SiegelGeneratorStep Ω W) (h : is_period_matrix Ω) :
    is_period_matrix W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.exi_130 ih

theorem finite_matrix_principle_1 : prescribed_local_factors_of_siegel_steps := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := PhasedCongruenceEquiv.gram_form_eq_divergence_pow (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.extend_algebraically_independent_coordinates (adjoint_approximation_of_generator_chain c h)
    obtain ⟨ε, hε⟩ := γ.exists_phase_composition δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, int_109, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, int_109, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z int_109
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem finite_matrix_principle_2 : local_factor_finite_matrix_condition := fun _ _ h a =>
  ⟨period_coordinate_none_1 h.1 a, fun m j => by rw [period_coordinate_lattice_shift, add_comm]⟩

theorem exists_congruent_automorphic_nonzero : exists_congruent_nonzero_automorphic_value := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.theta_period_value_ne_zero (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + residue_period_coordinates b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [residue_period_coordinates, torsion_card_le_degree_pow, period_lattice_vector, div_eq_inv_mul]
  · simp [theta_period_value, stable_of_integral_pairing, smul_smul, e]

end NumberFieldEmbeddings_1

end
