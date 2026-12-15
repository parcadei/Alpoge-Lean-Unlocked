import P.ExistsRootReflectionMatrix_M91664

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : period_coordinate_space (Fin g)}
  {χ : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

private theorem torsion_bound_add (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    torsion_card_le_degree_pow n (l + l') = torsion_card_le_degree_pow n l + torsion_card_le_degree_pow n l' := by
  rw [torsion_card_le_degree_pow, period_lattice_vector_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]

private theorem torsion_coordinate_neg (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    torsion_card_le_degree_pow n (-l) = -torsion_card_le_degree_pow n l := by
  ext <;> simp [torsion_card_le_degree_pow, period_lattice_vector]

private theorem exists_lattice_residue_decomposition (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : paired_residue_indices (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = integer_series_to_laurent b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := exists_laurent_congruence (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show integer_series_to_laurent (0 : paired_residue_indices (Fin g) N) = 0 by
      ext <;> simp [integer_series_to_laurent], zero_add]⟩

theorem congruent_mod_valuation.symm (h : congruent_mod_valuation N a a') : congruent_mod_valuation N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [torsion_coordinate_neg, ← hl, neg_sub]⟩

theorem congruent_mod_valuation.integral_condition_of_dvd (hM : M ≠ 0) (hN : N ∣ M) (h : congruent_mod_valuation N a a') : congruent_mod_valuation M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_zsmul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem add_period_congruent (a : period_coordinate_space (Fin g)) (b : paired_residue_indices (Fin g) N) :
    congruent_mod_valuation N (a + residue_period_coordinates b) a := by
  exact ⟨integer_series_to_laurent b, by
    rw [add_sub_cancel_left, residue_vector_eq_inv_smul_period, torsion_card_le_degree_pow]⟩

theorem level_zero_iff_exists_torsion : congruent_mod_valuation N a 0 ↔ ∃ l, a = torsion_card_le_degree_pow N l := by
  simp only [congruent_mod_valuation, sub_zero]

theorem congruent_mod_valuation.exists_congruent_residue_pair (hN : N ≠ 0) (h : congruent_mod_valuation N a' a) :
    ∃ b : paired_residue_indices (Fin g) N, congruent_mod_valuation 1 a' (a + residue_period_coordinates b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := exists_lattice_residue_decomposition hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, residue_vector_eq_inv_smul_period, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_add,
    period_lattice_vector_zsmul, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem PhasedCongruenceEquiv.exists_congruent_residue_pair (γ : PhasedCongruenceEquiv (Fin g)) (a : period_coordinate_space (Fin g)) (hN : N ≠ 0)
    (b : paired_residue_indices (Fin g) N) :
    ∃ b' : paired_residue_indices (Fin g) N, congruent_mod_valuation 1 (γ.map (a + residue_period_coordinates b'))
      (γ.map a + residue_period_coordinates b) := by
  have h : congruent_mod_valuation N (γ.map (γ.map.symm (γ.map a + residue_period_coordinates b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact add_period_congruent _ _
  obtain ⟨b', hb⟩ := ((γ.map_relation_iff _ _ _).1 h).exists_congruent_residue_pair hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.map_relation_iff _ _ _).2 hb.symm⟩

theorem PhasedCongruenceEquiv.exists_congruent_period_vector (γ : PhasedCongruenceEquiv (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : congruent_mod_valuation M a 0) :
    ∃ b : paired_residue_indices (Fin g) M, congruent_mod_valuation 1 (γ.map (residue_period_coordinates b)) a := by
  have h' : congruent_mod_valuation M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.integral_condition_of_dvd hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.map_relation_iff _ _ _).1 h').exists_congruent_residue_pair hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.map_relation_iff _ _ _).2 hb.symm⟩

theorem congruent_mod_valuation.period_coordinates_proportional (hP : local_factor_finite_matrix_condition) (h : congruent_mod_valuation 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, congruent_mod_valuation M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, is_period_matrix Ω → ∀ j,
      period_coordinate_2 Ω a' j = η * period_coordinate_2 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [torsion_card_le_degree_pow, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω h_mem_2487 j => hm ▸ (hP g Ω h_mem_2487 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, complex_phase, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h_loc_23187 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [complex_phase, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), torsion_card_le_degree_pow, real_pairing_smul_left_1,
        real_pairing_period_vectors]
    congr 1
    push_cast
    field_simp

theorem norm_period_matrix_factor_congr (hP : local_factor_finite_matrix_condition) (h_mem_2487 : is_period_matrix Ω) {A A' : Option (Fin g) →
    period_coordinate_space (Fin g)}
    (h : ∀ i, congruent_mod_valuation 1 (A i) (A' i)) : ‖period_matrix_factor Ω A‖ = ‖period_matrix_factor Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).period_coordinates_proportional hP
  have h3 : period_matrix_factor Ω A = (∏ i, η i) * period_matrix_factor Ω A' := by
    simp only [period_matrix_factor, h2 _ Ω h_mem_2487]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_period_matrix_row_smul (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → period_coordinate_space (Fin g)) :
    (of fun i j => η i * period_coordinate_2 Ω (A i) j).det = (∏ i, η i) * period_matrix_factor Ω A := by
  exact det_mul_column η _

theorem norm_complex_phase_eq_one (t : ℝ) : ‖complex_phase t‖ = 1 := by
  rw [complex_phase, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem MatrixReductionDomain.period_matrix_factor_ne_zero (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (h : MatrixReductionDomain N R F)
    (hN : N ≠ 0)
    (h_mem_2487 : is_period_matrix Ω) (a : period_coordinate_space (Fin g)) :
      ∃ I : Option (Fin g) → paired_residue_indices (Fin g) N, (period_matrix_factor Ω fun i =>
      a + residue_period_coordinates (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω h_mem_2487
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' h_mem_2487 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.exists_congruent_residue_pair a hN (I i)
  rw [← norm_period_matrix_factor_congr hP (h.exi_130 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + residue_period_coordinates (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.norm_phase_eq_one_1 _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem MatrixReductionDomain.matrix_condition_of_reduction_domain (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (h : MatrixReductionDomain N R F)
    (hN : N ≠ 0) :
    level_dimension_condition g N := by
  intro Ω h_mem_2487 a h0
  obtain ⟨I, hI⟩ := h.period_matrix_factor_ne_zero hP hA hN h_mem_2487 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => complex_phase_ne_zero _) hI
    ((det_period_matrix_row_smul Ω (fun i => complex_phase (real_pairing (residue_period_coordinates (I i)) a)) fun i =>
      a + residue_period_coordinates (I i)).symm.trans (congrFun h0 I))

theorem holomorphic_norm_ne_zero (hP : local_factor_finite_matrix_condition) (hC : exists_congruent_nonzero_automorphic_value) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (h_mem_2487 : is_period_matrix Ω) :
    ∃ χ : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) M, relation_map_condition χ ∧ ∀ c,
      theta_value_1 Ω (residue_period_coordinates (χ c)) ≠ 0 := by
  have key (c : paired_residue_indices (Fin g) 2) :
    ∃ b : paired_residue_indices (Fin g) M, congruent_mod_valuation 2 (residue_period_coordinates b) (torsion_card_le_degree_pow 4 (integer_series_to_laurent c)) ∧
    theta_value_1 Ω (residue_period_coordinates b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω h_mem_2487 (torsion_card_le_degree_pow 4 (integer_series_to_laurent c))
    obtain ⟨b, hb⟩ := ((ha.integral_condition_of_dvd hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((level_zero_iff_exists_torsion.2 ⟨_, rfl⟩).integral_condition_of_dvd hM h₄)).exists_congruent_residue_pair hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.period_coordinates_proportional hP
    refine ⟨b, (hb.symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω h_mem_2487 a).1, hη Ω h_mem_2487, (hP g Ω h_mem_2487 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 hq
  obtain ⟨c, l', rfl⟩ := exists_lattice_residue_decomposition two_ne_zero l
  refine ⟨c, (h1 c).trans (congruent_mod_valuation.symm ⟨l', ?_⟩)⟩
  rw [torsion_bound_add, add_sub_cancel_left, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_zsmul, smul_smul]
  norm_num

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : period_coordinate_space (Fin g)}
  {χ : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

private theorem relation_witness_card (g M : ℕ) : Fintype.card (paired_residue_indices (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem card_binary_relation_witnesses (g : ℕ) : Fintype.card (paired_residue_indices (Fin g) 2) = 4 ^ g := by
  rw [relation_witness_card, pow_mul]; norm_num

theorem period_coordinates_congruent_zero (hM : M ≠ 0) (hN : N ∣ M) (b : paired_residue_indices (Fin g) N) :
    congruent_mod_valuation M (residue_period_coordinates b) 0 := by
  simpa using (add_period_congruent 0 b).integral_condition_of_dvd hM hN

theorem theta_coordinate_products_congr {ρ ρ' : period_coordinate_space (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : paired_residue_indices (Fin g) M, ρ (residue_period_coordinates b) = ρ' (residue_period_coordinates b))
    (h' : ∀ b : paired_residue_indices (Fin g) N,
      ρ (a + residue_period_coordinates b) = ρ' (a + residue_period_coordinates b)) :
      theta_coordinate_products N M a χ ρ = theta_coordinate_products N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [theta_coordinate_products, h, h']

theorem PhasedCongruenceEquiv.PrescribedLocalFactors.theta_coordinate_products_transform (hP : local_factor_finite_matrix_condition) (h_mem_2487 : is_period_matrix Ω) (h_loc_12475 : is_period_matrix Ω')
    (h : γ.PrescribedLocalFactors Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ theta_coordinate_products N M a χ (period_coordinate_2 Ω) = c • theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : period_coordinate_space (Fin g)) : period_coordinate_2 Ω a none = c * γ.phased_period_coordinate Ω' a none := by
    rw [(hP g Ω h_mem_2487 a).1, hT, PhasedCongruenceEquiv.phased_period_coordinate, (hP g Ω' h_loc_12475 _).1, mul_assoc]
  refine ⟨c ^ matrix_dimension g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [theta_coordinate_products, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [theta_coordinate_products, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, card_binary_relation_witnesses, matrix_dimension, matrix_index_size]
    ring
  · have h₁ : (of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate Ω'
      (a + residue_period_coordinates (I i)) j).det =
        (∏ i, complex_phase (real_pairing (residue_period_coordinates (I i)) a)) * ((∏ i,
          γ.phase (a + residue_period_coordinates (I i))) *
          period_matrix_factor Ω' fun i => γ.map (a + residue_period_coordinates (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_period_matrix_row_smul]
      simp only [PhasedCongruenceEquiv.phased_period_coordinate, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + residue_period_coordinates (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [theta_coordinate_products, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_period_matrix_row_smul Ω (fun i =>
      complex_phase (real_pairing (residue_period_coordinates (I i)) a)) fun i => a + residue_period_coordinates (I i),
        h₀, matrix_dimension, matrix_index_size]
    simp only [mul_pow, h₂]
    ring

theorem PhasedCongruenceEquiv.exists_phase_of_congruence (hP : local_factor_finite_matrix_condition) (γ : PhasedCongruenceEquiv (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : congruent_mod_valuation M a 0) :
    ∃ (b : paired_residue_indices (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, is_period_matrix Ω → ∀ j,
      γ.phased_period_coordinate Ω a j = η * period_coordinate_2 Ω (residue_period_coordinates b) j := by
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.map_relation_iff _ _ _).2 ha).trans (γ.map_zero.integral_condition_of_dvd hM h₂.two_dvd)).exists_congruent_residue_pair
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.period_coordinates_proportional hP
  refine ⟨b, γ.phase (torsion_card_le_degree_pow M l) * η, ?_, fun Ω h_mem_2487 j => by rw [PhasedCongruenceEquiv.phased_period_coordinate, h Ω h_mem_2487, mul_assoc]⟩
  rw [mul_pow, γ.phase_pow_eq_one M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (period_coordinates_congruent_zero hM dvd_rfl b), one_pow]

theorem exists_bounded_phased_congruence_family (hP : local_factor_finite_matrix_condition) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : congruent_mod_valuation M a 0)
    (χ : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → PhasedCongruenceEquiv (Fin g)),
      Fintype.card S ≤ matrix_level_bound g M ∧ (∀ s, (δ s).torsion_phase_transformation) ∧ ∀ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation →
        ∃ s, ∀ Ω, is_period_matrix Ω →
        theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω) = theta_coordinate_products N M a χ ((δ s).phased_period_coordinate Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : paired_residue_indices (Fin g) M ⊕ paired_residue_indices (Fin g) N → period_coordinate_space (Fin g) :=
    Sum.elim residue_period_coordinates fun b => a + residue_period_coordinates b
  have hp : ∀ x, congruent_mod_valuation M (p x) 0 := by
    rintro (b | b)
    · exact period_coordinates_congruent_zero hM dvd_rfl b
    · exact ((add_period_congruent a b).integral_condition_of_dvd hM hN).trans ha
  let h_loc_16316 (γ : PhasedCongruenceEquiv (Fin g)) (κ : paired_residue_indices (Fin g) M ⊕ paired_residue_indices (Fin g) N →
    paired_residue_indices (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, is_period_matrix Ω → ∀ j, γ.phased_period_coordinate Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * period_coordinate_2 Ω
      (residue_period_coordinates (κ x).1) j
  have hc (γ : PhasedCongruenceEquiv (Fin g)) : ∃ κ, h_loc_16316 γ κ := by
    choose b η hη h using fun x => γ.exists_phase_of_congruence hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω h_mem_2487 j => by rw [h x Ω h_mem_2487, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation ∧ h_loc_16316 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, relation_witness_card, relation_witness_card,
      Fintype.card_fin, matrix_level_bound]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation ∧ h_loc_16316 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (h_mem_2487 : is_period_matrix Ω) (x) : γ.phased_period_coordinate Ω (p x) = he.choose.phased_period_coordinate Ω (p x) :=
      funext fun j => (hκ x Ω h_mem_2487 j).trans (he.choose_spec.2 x Ω h_mem_2487 j).symm
    exact ⟨⟨κ, he⟩, fun Ω h_mem_2487 => theta_coordinate_products_congr (fun b => key Ω h_mem_2487 (.inl b)) fun b =>
      key Ω h_mem_2487 (.inr b)⟩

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
  · have hp : ‖∏ c, γ.phased_period_coordinate Ω (residue_period_coordinates (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_binary_relation_witnesses, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (height_bihomogeneous_le _ _).trans h_le_5528
    rw [theta_coordinate_products, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * matrix_index_size g + 1) := by
          gcongr
          exact (height_bihomogeneous_le _ _).trans h_le_5528
      _ = _ := by rw [matrix_dimension, matrix_index_size]; ring
  · have hd : ‖(of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate Ω
      (a + residue_period_coordinates (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate Ω
          (a + residue_period_coordinates (I i)) j) fun i j => by
          change ‖complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate Ω
            (a + residue_period_coordinates (I i)) j‖ ≤ B
          rw [norm_mul, norm_complex_phase_eq_one, one_mul]
          exact height_bihomogeneous_le _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_le_5528
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      complex_phase (real_pairing (residue_period_coordinates (I i)) a) * γ.phased_period_coordinate Ω (a + residue_period_coordinates
        (I i)) j).det‖ ≤ T := by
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

theorem MatrixReductionDomain.exists_phased_coordinate_norm_ge_half (hP : local_factor_finite_matrix_condition) (h : MatrixReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (h_mem_2487 : Ω ∈ F) (γ : PhasedCongruenceEquiv (Fin g)) :
      ∃ b : paired_residue_indices (Fin g) M, 1 / 2 ≤ ‖γ.phased_period_coordinate Ω (residue_period_coordinates b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω h_mem_2487
  obtain ⟨b, hb⟩ :=
    γ.exists_congruent_period_vector hM h₂ (period_coordinates_congruent_zero hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.period_coordinates_proportional hP
  refine ⟨b, ?_⟩
  rwa [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, γ.norm_phase_eq_one_1, one_mul, hj Ω (h.exi_130 Ω h_mem_2487), norm_mul, hη, one_mul,
    (hP g Ω (h.exi_130 Ω h_mem_2487) _).1]

theorem MatrixReductionDomain.theta_product_dimension_estimate (hP : local_factor_finite_matrix_condition) (h : MatrixReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (h_mem_2487 : Ω ∈ F) : 1 ≤ 2 ^ matrix_dimension g * ‖theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_phased_coordinate_norm_ge_half hP hM h₂ hN h_mem_2487 γ
  have h₁ := norm_le_pi_norm (theta_coordinate_products N M a χ (γ.phased_period_coordinate Ω)) (.inl b)
  rw [theta_coordinate_products, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ matrix_dimension g * (1 / 2) ^ matrix_dimension g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end NumberFieldEmbeddings_1

end
