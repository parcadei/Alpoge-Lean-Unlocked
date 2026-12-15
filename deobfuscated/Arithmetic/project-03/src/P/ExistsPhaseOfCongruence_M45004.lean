import P.IntegralConditionOfDvd_M96529

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

private theorem relation_witness_card (g M : ℕ) : Fintype.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem card_binary_relation_witnesses (g : ℕ) : Fintype.card (FiniteRelationWitnesses (Fin g) 2) = 4 ^ g := by
  rw [relation_witness_card, pow_mul]; norm_num

theorem relation_witness_congruent_zero (hM : M ≠ 0) (hN : N ∣ M) (b : FiniteRelationWitnesses (Fin g) N) : congruent_mod_valuation M (field_range_le_of_ratios_generate b) 0 := by
  simpa using (congruent_add_multiple 0 b).integral_condition_of_dvd hM hN

theorem theta_coordinate_products_congr {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : FiniteRelationWitnesses (Fin g) M, ρ (field_range_le_of_ratios_generate b) = ρ' (field_range_le_of_ratios_generate b))
    (h' : ∀ b : FiniteRelationWitnesses (Fin g) N, ρ (a + field_range_le_of_ratios_generate b) = ρ' (a + field_range_le_of_ratios_generate b)) : theta_coordinate_products N M a χ ρ = theta_coordinate_products N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [theta_coordinate_products, h, h']

theorem PhasedCongruenceEquiv.PrescribedLocalFactors.theta_coordinate_products_transform (hP : local_factor_finite_matrix_condition) (h_mem_2487 : Adj_101 Ω) (h_loc_12475 : Adj_101 Ω') (h : γ.PrescribedLocalFactors Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ theta_coordinate_products N M a χ (exists_glued_residue_data Ω) = c • theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : exists_glued_residue_data Ω a none = c * γ.phased_period_coordinate Ω' a none := by
    rw [(hP g Ω h_mem_2487 a).1, hT, PhasedCongruenceEquiv.phased_period_coordinate, (hP g Ω' h_loc_12475 _).1, mul_assoc]
  refine ⟨c ^ matrix_dimension g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [theta_coordinate_products, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [theta_coordinate_products, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, card_binary_relation_witnesses, matrix_dimension, matrix_index_size]
    ring
  · have h₁ : (of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate Ω' (a + field_range_le_of_ratios_generate (I i)) j).det =
        (∏ i, ex (sym (field_range_le_of_ratios_generate (I i)) a)) * ((∏ i, γ.phase (a + field_range_le_of_ratios_generate (I i))) *
          period_matrix_factor Ω' fun i => γ.map (a + field_range_le_of_ratios_generate (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_row_scale_period_matrix]
      simp only [PhasedCongruenceEquiv.phased_period_coordinate, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + field_range_le_of_ratios_generate (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [theta_coordinate_products, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_row_scale_period_matrix Ω (fun i => ex (sym (field_range_le_of_ratios_generate (I i)) a)) fun i => a + field_range_le_of_ratios_generate (I i), h₀, matrix_dimension, matrix_index_size]
    simp only [mul_pow, h₂]
    ring

theorem PhasedCongruenceEquiv.exists_phase_of_congruence (hP : local_factor_finite_matrix_condition) (γ : PhasedCongruenceEquiv (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : congruent_mod_valuation M a 0) :
    ∃ (b : FiniteRelationWitnesses (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, Adj_101 Ω → ∀ j, γ.phased_period_coordinate Ω a j = η * exists_glued_residue_data Ω (field_range_le_of_ratios_generate b) j := by
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 ha
  obtain ⟨b, hb⟩ := (((γ.map_relation_iff _ _ _).2 ha).trans (γ.map_zero.integral_condition_of_dvd hM h₂.two_dvd)).projective_sequence_ultrafilter_bound hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.residue_data_proportional hP
  refine ⟨b, γ.phase (torsion_card_le_degree_pow M l) * η, ?_, fun Ω h_mem_2487 j => by rw [PhasedCongruenceEquiv.phased_period_coordinate, h Ω h_mem_2487, mul_assoc]⟩
  rw [mul_pow, γ.phase_pow_eq_one M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (relation_witness_congruent_zero hM dvd_rfl b), one_pow]

theorem exists_bounded_phased_congruence_family (hP : local_factor_finite_matrix_condition) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : congruent_mod_valuation M a 0)
    (χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → PhasedCongruenceEquiv (Fin g)),
      Fintype.card S ≤ matrix_level_bound g M ∧ (∀ s, (δ s).torsion_phase_transformation) ∧ ∀ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation → ∃ s, ∀ Ω, Adj_101 Ω →
        theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) = theta_coordinate_products N M a χ ((δ s).phased_period_coordinate Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : FiniteRelationWitnesses (Fin g) M ⊕ FiniteRelationWitnesses (Fin g) N → V (Fin g) := Sum.elim field_range_le_of_ratios_generate fun b => a + field_range_le_of_ratios_generate b
  have hp : ∀ x, congruent_mod_valuation M (p x) 0 := by
    rintro (b | b)
    · exact relation_witness_congruent_zero hM dvd_rfl b
    · exact ((congruent_add_multiple a b).integral_condition_of_dvd hM hN).trans ha
  let h_loc_16316 (γ : PhasedCongruenceEquiv (Fin g)) (κ : FiniteRelationWitnesses (Fin g) M ⊕ FiniteRelationWitnesses (Fin g) N → FiniteRelationWitnesses (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, Adj_101 Ω → ∀ j, γ.phased_period_coordinate Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * exists_glued_residue_data Ω (field_range_le_of_ratios_generate (κ x).1) j
  have hc (γ : PhasedCongruenceEquiv (Fin g)) : ∃ κ, h_loc_16316 γ κ := by
    choose b η hη h using fun x => γ.exists_phase_of_congruence hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω h_mem_2487 j => by rw [h x Ω h_mem_2487, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation ∧ h_loc_16316 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, relation_witness_card, relation_witness_card, Fintype.card_fin, matrix_level_bound]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation ∧ h_loc_16316 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (h_mem_2487 : Adj_101 Ω) (x) : γ.phased_period_coordinate Ω (p x) = he.choose.phased_period_coordinate Ω (p x) :=
      funext fun j => (hκ x Ω h_mem_2487 j).trans (he.choose_spec.2 x Ω h_mem_2487 j).symm
    exact ⟨⟨κ, he⟩, fun Ω h_mem_2487 => theta_coordinate_products_congr (fun b => key Ω h_mem_2487 (.inl b)) fun b => key Ω h_mem_2487 (.inr b)⟩

theorem norm_theta_product_le_degree_bound (hB : derivation_tuple_condition) (hM : M ≠ 0) (hR : R ≠ 0) (h : matrix_tolerance_condition (1 / R) Ω) :
    ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω)‖ ≤ iterated_degree_bound g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with h_arg_4920
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have height_bihomogeneous_le (a j) : ‖γ.phased_period_coordinate Ω a j‖ ≤ B := by
    rw [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, γ.norm_phase_eq_one_1, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have adm_100 : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have h_le_5528 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ adm_100 (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have wed_100 : (iterated_degree_bound g M R : ℝ) = T ^ matrix_dimension g := by
    rw [iterated_degree_bound, hT, h_arg_4920]
    push_cast
    rfl
  rw [wed_100]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [theta_coordinate_products, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((height_bihomogeneous_le _ _).trans h_le_5528) _
  · have hp : ‖∏ c, γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_binary_relation_witnesses, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (height_bihomogeneous_le _ _).trans h_le_5528
    rw [theta_coordinate_products, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * matrix_index_size g + 1) := by
          gcongr
          exact (height_bihomogeneous_le _ _).trans h_le_5528
      _ = _ := by rw [matrix_dimension, matrix_index_size]; ring
  · have hd : ‖(of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate Ω (a + field_range_le_of_ratios_generate (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate Ω (a + field_range_le_of_ratios_generate (I i)) j) fun i j => by
          change ‖ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate Ω (a + field_range_le_of_ratios_generate (I i)) j‖ ≤ B
          rw [norm_mul, norm_ex_1, one_mul]
          exact height_bihomogeneous_le _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_le_5528
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate Ω (a + field_range_le_of_ratios_generate (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [theta_coordinate_products, norm_mul, norm_pow]
    calc _ ≤ T ^ matrix_index_size g * T := by
          gcongr
          exact (height_bihomogeneous_le _ _).trans h_le_5528
      _ ≤ _ := by
          rw [← pow_succ, matrix_dimension]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (matrix_index_size g)])

theorem MatrixReductionDomain.exists_phased_coordinate_norm_ge_half (hP : local_factor_finite_matrix_condition) (h : MatrixReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (h_mem_2487 : Ω ∈ F) (γ : PhasedCongruenceEquiv (Fin g)) : ∃ b : FiniteRelationWitnesses (Fin g) M, 1 / 2 ≤ ‖γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω h_mem_2487
  obtain ⟨b, hb⟩ := γ.exists_congruent_witness hM h₂ (relation_witness_congruent_zero hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.residue_data_proportional hP
  refine ⟨b, ?_⟩
  rwa [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, γ.norm_phase_eq_one_1, one_mul, hj Ω (h.exi_130 Ω h_mem_2487), norm_mul, hη, one_mul,
    (hP g Ω (h.exi_130 Ω h_mem_2487) _).1]

theorem MatrixReductionDomain.theta_product_dimension_estimate (hP : local_factor_finite_matrix_condition) (h : MatrixReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (h_mem_2487 : Ω ∈ F) : 1 ≤ 2 ^ matrix_dimension g * ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_phased_coordinate_norm_ge_half hP hM h₂ hN h_mem_2487 γ
  have h₁ := norm_le_pi_norm (theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω)) (.inl b)
  rw [theta_coordinate_products, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ matrix_dimension g * (1 / 2) ^ matrix_dimension g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end NumberFieldEmbeddings_1
