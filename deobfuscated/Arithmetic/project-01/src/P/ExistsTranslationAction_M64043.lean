import P.TendstoOfFlatValuationTransfer_M27526
import P.GramFormEqDivergencePow_M65050

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

private theorem exists_period_relation_witness (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : FiniteRelationWitnesses (Fin g) M, congruent_mod_valuation M (f (field_range_le_of_ratios_generate b)) 0)
    (h₂ : ∀ b : FiniteRelationWitnesses (Fin g) M, ∃ b' : FiniteRelationWitnesses (Fin g) M, congruent_mod_valuation 1 (f (field_range_le_of_ratios_generate b')) (field_range_le_of_ratios_generate b)) :
    ∃ (σ : FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M) (η : FiniteRelationWitnesses (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, congruent_mod_valuation 1 (f (field_range_le_of_ratios_generate b)) (field_range_le_of_ratios_generate (σ b))) ∧ ∀ e Ω z b,
        complex_relation_coefficient b • theta_summand_1 e Ω z (f (field_range_le_of_ratios_generate b)) = η b • complex_relation_coefficient (σ b) • theta_summand_1 e Ω z (field_range_le_of_ratios_generate (σ b)) := by
  have h₃ (b : FiniteRelationWitnesses (Fin g) M) : ∃ (b' : FiniteRelationWitnesses (Fin g) M) (l : _), f (field_range_le_of_ratios_generate b) = field_range_le_of_ratios_generate b' + exists_kernel_vector_or_bounded_multiplier l := by
    obtain ⟨b', l, e⟩ := (h₁ b).projective_sequence_ultrafilter_bound hM
    exact ⟨b', l, by simpa [torsion_card_le_degree_pow, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : congruent_mod_valuation 1 (f (field_range_le_of_ratios_generate b)) (field_range_le_of_ratios_generate (σ b)) := ⟨l b, by simp [hσ, torsion_card_le_degree_pow]⟩
  refine ⟨σ, fun b => complex_relation_coefficient b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (field_range_le_of_ratios_generate (σ b)) (exists_kernel_vector_or_bounded_multiplier (l b))) / complex_relation_coefficient (σ b),
    fun b => (h₂ b).imp fun b' e => eq_of_ratio_field_data ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : FiniteRelationWitnesses (Fin g) M) : complex_relation_coefficient b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, relation_factor_pow_eq_one, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, period_phase_pow_eq_one hM]
    simp
  · rw [hσ, theta_summand_lattice_translate, smul_smul, smul_smul, div_mul_cancel₀ _ (show complex_relation_coefficient (σ b) ≠ 0 from AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]

theorem IntegralSymplecticAffineMap.exists_phase_with_local_factors (T : IntegralSymplecticAffineMap (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : TwoSidedPhaseData g M, ∀ Ω W κ a, Adj_101 Ω → Adj_101 W → T.symplectic_period_relation Ω W κ →
      s.PrescribedLocalFactors (Ω, eve_101 Ω a) (W, eve_101 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_phase_representation
  obtain ⟨σ, η, hσ, hη, hc, height_bihomogeneous_le⟩ := exists_period_relation_witness hM γ.map (fun b => ((γ.map_relation_iff M _ _).2
    (relation_witness_congruent_zero hM dvd_rfl b)).trans (γ.map_zero.congruent_of_even_modulus h₂ hM))
    fun b => γ.exists_congruent_witness hM h₂ (relation_witness_congruent_zero hM dvd_rfl b)
  have k (b : FiniteRelationWitnesses (Fin g) M) : (γ.phase (field_range_le_of_ratios_generate b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, AdjointGeneratingTriple.integral_generator_mod_prime, ← torsion_card_le_degree_pow, γ.phase_pow_eq_one M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (field_range_le_of_ratios_generate b) * η b) fun b => γ.phase (field_range_le_of_ratios_generate b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a h_mem_2487 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.map_relation_iff 4 _ _).1 (hq.trans (γ.map_zero.congruent_of_even_modulus (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ((γ.map_relation_iff 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := period_translation_formula_1 h_mem_2487 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.symplectic_theta_transform h_mem_2487 hW
  obtain ⟨d₃, B₃, h_arg_9912, t₃, e₃⟩ := period_translation_formula_1 hW (eve_101 W (T.map a)) (-T.map a)
  have z₃ : eve_101 W (T.map a) + eve_101 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), scale_estimate_real_smul]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_arg_9912, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (field_range_le_of_ratios_generate b) * η b) • theta_value_derivative_vector M _ (.inl (σ b))) ᵥ* _
    rw [theta_relation_eq_smul h_mem_2487, theta_relation_eq_smul hW, mul_smul, ← height_bihomogeneous_le, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (field_range_le_of_ratios_generate b) * η b) • theta_value_derivative_vector M _ (.inr (σ b))) ᵥ* _
    rw [orbit_term_inr h_mem_2487, orbit_term_inr hW, mul_smul (γ.phase _), ← height_bihomogeneous_le, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (field_range_le_of_ratios_generate b) a) * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map a + T.map (field_range_le_of_ratios_generate b))) *
        ex (sym (T.map a + (T.map (field_range_le_of_ratios_generate b) + torsion_card_le_degree_pow 2 T.mat_110)) (-T.map a)) =
        ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map (field_range_le_of_ratios_generate b))) := by
      rw [← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add, ← ofReal_add, ← ofReal_add, ← T.sym_map (field_range_le_of_ratios_generate b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination complex_relation_coefficient b * d₁ * κ * d₃ * e

theorem exists_translation_action (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : TwoSidedPhaseData g M,
    ∀ Ω z, Adj_101 Ω → s.PrescribedLocalFactors (Ω, z + eve_101 Ω (torsion_card_le_degree_pow M l)) (Ω, z) := by
  have h₀ : congruent_mod_valuation M (torsion_card_le_degree_pow M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, height_bihomogeneous_le⟩ := exists_period_relation_witness hM (torsion_card_le_degree_pow M l + ·) (fun b => (congruent_add_multiple _ b).trans h₀)
    fun b => (((relation_witness_congruent_zero hM dvd_rfl b).trans h₀.symm).projective_sequence_ultrafilter_bound hM).imp fun _ => congruent_mod_valuation.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (field_range_le_of_ratios_generate b) (torsion_card_le_degree_pow M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z h_mem_2487 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, AdjointGeneratingTriple.integral_generator_mod_prime, torsion_card_le_degree_pow, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding]
    generalize (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := period_translation_formula_1 h_mem_2487 z (torsion_card_le_degree_pow M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • theta_value_derivative_vector M _ (.inl b)) ᵥ* _
    rw [theta_relation_eq_smul h_mem_2487, theta_relation_eq_smul h_mem_2487, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (field_range_le_of_ratios_generate b) (torsion_card_le_degree_pow M l)) * η b) • theta_value_derivative_vector M _ (.inr (σ b))) ᵥ* _
    rw [orbit_term_inr h_mem_2487, orbit_term_inr h_mem_2487, mul_smul, ← height_bihomogeneous_le, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end NumberFieldEmbeddings_1
