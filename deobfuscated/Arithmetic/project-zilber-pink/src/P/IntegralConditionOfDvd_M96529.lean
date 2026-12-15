import P.ThetaCoordinateProducts_M09064
import P.ExistsRootReflectionMatrix_M51034

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

private theorem torsion_bound_add (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    torsion_card_le_degree_pow n (l + l') = torsion_card_le_degree_pow n l + torsion_card_le_degree_pow n l' := by
  rw [torsion_card_le_degree_pow, weierstrass_p_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]

private theorem torsion_coordinate_neg (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : torsion_card_le_degree_pow n (-l) = -torsion_card_le_degree_pow n l := by
  ext <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier]

private theorem exists_lattice_residue_decomposition_1 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : FiniteRelationWitnesses (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : FiniteRelationWitnesses (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem congruent_mod_valuation.symm (h : congruent_mod_valuation N a a') : congruent_mod_valuation N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [torsion_coordinate_neg, ← hl, neg_sub]⟩

theorem congruent_mod_valuation.integral_condition_of_dvd (hM : M ≠ 0) (hN : N ∣ M) (h : congruent_mod_valuation N a a') : congruent_mod_valuation M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_pair_smul_1, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem congruent_add_multiple (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) N) : congruent_mod_valuation N (a + field_range_le_of_ratios_generate b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, integral_generator_mod_prime, torsion_card_le_degree_pow]⟩

theorem level_zero_iff_exists_torsion : congruent_mod_valuation N a 0 ↔ ∃ l, a = torsion_card_le_degree_pow N l := by
  simp only [congruent_mod_valuation, sub_zero]

theorem congruent_mod_valuation.projective_sequence_ultrafilter_bound (hN : N ≠ 0) (h : congruent_mod_valuation N a' a) : ∃ b : FiniteRelationWitnesses (Fin g) N, congruent_mod_valuation 1 a' (a + field_range_le_of_ratios_generate b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := exists_lattice_residue_decomposition_1 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, integral_generator_mod_prime, torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, period_pair_smul_1, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem PhasedCongruenceEquiv.projective_sequence_ultrafilter_bound (γ : PhasedCongruenceEquiv (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : FiniteRelationWitnesses (Fin g) N) :
    ∃ b' : FiniteRelationWitnesses (Fin g) N, congruent_mod_valuation 1 (γ.map (a + field_range_le_of_ratios_generate b')) (γ.map a + field_range_le_of_ratios_generate b) := by
  have h : congruent_mod_valuation N (γ.map (γ.map.symm (γ.map a + field_range_le_of_ratios_generate b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact congruent_add_multiple _ _
  obtain ⟨b', hb⟩ := ((γ.map_relation_iff _ _ _).1 h).projective_sequence_ultrafilter_bound hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.map_relation_iff _ _ _).2 hb.symm⟩

theorem PhasedCongruenceEquiv.exists_congruent_witness (γ : PhasedCongruenceEquiv (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : congruent_mod_valuation M a 0) :
    ∃ b : FiniteRelationWitnesses (Fin g) M, congruent_mod_valuation 1 (γ.map (field_range_le_of_ratios_generate b)) a := by
  have h' : congruent_mod_valuation M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.integral_condition_of_dvd hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.map_relation_iff _ _ _).1 h').projective_sequence_ultrafilter_bound hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.map_relation_iff _ _ _).2 hb.symm⟩

theorem congruent_mod_valuation.residue_data_proportional (hP : local_factor_finite_matrix_condition) (h : congruent_mod_valuation 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, congruent_mod_valuation M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, Adj_101 Ω → ∀ j, exists_glued_residue_data Ω a' j = η * exists_glued_residue_data Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [torsion_card_le_degree_pow, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω h_mem_2487 j => hm ▸ (hP g Ω h_mem_2487 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h_loc_23187 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), torsion_card_le_degree_pow, sym_smul_left, sym_lattice_embedding]
    congr 1
    push_cast
    field_simp

theorem norm_period_matrix_factor_congr (hP : local_factor_finite_matrix_condition) (h_mem_2487 : Adj_101 Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, congruent_mod_valuation 1 (A i) (A' i)) : ‖period_matrix_factor Ω A‖ = ‖period_matrix_factor Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).residue_data_proportional hP
  have h3 : period_matrix_factor Ω A = (∏ i, η i) * period_matrix_factor Ω A' := by
    simp only [period_matrix_factor, h2 _ Ω h_mem_2487]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_row_scale_period_matrix (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * exists_glued_residue_data Ω (A i) j).det = (∏ i, η i) * period_matrix_factor Ω A := by
  exact det_mul_column η _

theorem norm_ex_1 (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem MatrixReductionDomain.period_matrix_factor_ne_zero (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (h : MatrixReductionDomain N R F) (hN : N ≠ 0)
    (h_mem_2487 : Adj_101 Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → FiniteRelationWitnesses (Fin g) N, (period_matrix_factor Ω fun i => a + field_range_le_of_ratios_generate (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω h_mem_2487
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' h_mem_2487 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.projective_sequence_ultrafilter_bound a hN (I i)
  rw [← norm_period_matrix_factor_congr hP (h.exi_130 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + field_range_le_of_ratios_generate (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.norm_phase_eq_one_1 _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem MatrixReductionDomain.matrix_condition_of_reduction_domain (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (h : MatrixReductionDomain N R F) (hN : N ≠ 0) :
    level_dimension_condition g N := by
  intro Ω h_mem_2487 a h0
  obtain ⟨I, hI⟩ := h.period_matrix_factor_ne_zero hP hA hN h_mem_2487 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ex_pow_succ_ne_zero _) hI
    ((det_row_scale_period_matrix Ω (fun i => ex (sym (field_range_le_of_ratios_generate (I i)) a)) fun i => a + field_range_le_of_ratios_generate (I i)).symm.trans (congrFun h0 I))

theorem holomorphic_norm_ne_zero (hP : local_factor_finite_matrix_condition) (hC : exists_congruent_nonzero_automorphic_value) (hM : M ≠ 0) (h₄ : 4 ∣ M) (h_mem_2487 : Adj_101 Ω) :
    ∃ χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M, relation_map_condition χ ∧ ∀ c, EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate (χ c)) ≠ 0 := by
  have key (c : FiniteRelationWitnesses (Fin g) 2) : ∃ b : FiniteRelationWitnesses (Fin g) M, congruent_mod_valuation 2 (field_range_le_of_ratios_generate b) (torsion_card_le_degree_pow 4 (up c)) ∧ EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω h_mem_2487 (torsion_card_le_degree_pow 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.integral_condition_of_dvd hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((level_zero_iff_exists_torsion.2 ⟨_, rfl⟩).integral_condition_of_dvd hM h₄)).projective_sequence_ultrafilter_bound hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.residue_data_proportional hP
    refine ⟨b, (hb.symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω h_mem_2487 a).1, hη Ω h_mem_2487, (hP g Ω h_mem_2487 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 hq
  obtain ⟨c, l', rfl⟩ := exists_lattice_residue_decomposition_1 two_ne_zero l
  refine ⟨c, (h1 c).trans (congruent_mod_valuation.symm ⟨l', ?_⟩)⟩
  rw [torsion_bound_add, add_sub_cancel_left, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_pair_smul_1, smul_smul]
  norm_num

end NumberFieldEmbeddings_1
