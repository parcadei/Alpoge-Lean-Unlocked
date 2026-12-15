import P.InseparableResidueComparison_M45289
import P.ExistsQuarticDuplicationMatrix_M37412
import P.ExistsIntermediateFieldWithIndepGenera_M95000
import P.ExistsExponentialCountingParameters_M72749

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.EffectiveForm_1 (norm_sq_mul_pow_le_sum_of_squares)
open SmoothHypersurfaces_1.PolynomialGrowth (valuation_comap_eq_one valuation_factors_eq_one)


theorem discriminant_condition_of_valuation_and_matrix : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → finite_ball_dedekind_extension_condition → dedekind_norm_condition_2 → dedekind_integrality_condition_18 → dedekind_field_condition_107 := by
  intro o option_elim_comp_1 ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, h_loc_502, abv_100⟩
  obtain ⟨h_loc_8047, hle_110, h5⟩ := option_elim_comp_1.number_field_valuation_2
  have combine_algebra_blocks := o.matrix_action_on_polynomial
  have sh := o.logarithmic_height_condition_8
  have admissible_polynomial_family_estimate := o.finite_field_condition_2
  have block_diagonal_adjoint := option_elim_comp_1.log_exp_condition
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((option_elim_comp_1.primitive_recursive f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((option_elim_comp_1.primitive_recursive f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_loc_8047 σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A h_loc_502 h_loc_502) hle_110) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) h_loc_502) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have exists_square_decomposition_of_quartic : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 exists_square_decomposition_of_quartic ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_loc_8047 σ + (σ + σ + 4)) = PeriodGrowthBounds
  have local_congruence_of_intertwining := fun {c : ℕ} (l : c ≤ PeriodGrowthBounds) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (block_diagonal_adjoint c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have mul_le_small_rpow := fun {c : ℕ} (l : c ≤ PeriodGrowthBounds) => (block_diagonal_adjoint 0 0 _ 0 c _ 0 r1 hX).2.1.trans (local_congruence_of_intertwining l hX le_rfl)
  have deformed_anticommutator : (2 : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares PeriodGrowthBounds (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (mul_le_small_rpow (c := 2) (by omega))
  have x1 := one_le_two.trans deformed_anticommutator
  have H2 : (1 : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (block_diagonal_adjoint _ 0 _ 0 0 _ 0 r1 hX).1
  have exi_119 : c₆ σ * H ^ c₆ σ ≤ norm_sq_mul_pow_le_sum_of_squares (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (block_diagonal_adjoint 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (block_diagonal_adjoint 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (block_diagonal_adjoint 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (block_diagonal_adjoint 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (block_diagonal_adjoint _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have local_measure_eq : cone_transform_condition n d a b (map (algebraMap K L) F) := ((admissible_polynomial_family_estimate s N n d a b K F).2 L _).2 hF
  have exists_congruent_lift_of_small_coordinates := fun w => (((admissible_polynomial_family_estimate s N n d a b L _).1 local_measure_eq).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (abv_100 σ s N n d a b L _ hσ ha (exists_congruent_lift_of_small_coordinates g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((combine_algebra_blocks s N L _).2.2.2.1 d local_measure_eq.multiadditive_extension).2.1] at hT
  obtain ⟨h, common_divisor_coordinates⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← common_divisor_coordinates] at hT
  replace hT := fun α => NumberFieldValuation.mono (hT α) exi_119
  obtain ⟨D, hD, h_loc_20087, hW⟩ := h4 σ s N n d a b L _ hσ ha (exists_congruent_lift_of_small_coordinates h) _ H2 hT
  obtain ⟨L', _, _, _, h_loc_22745, hL'⟩ := SmoothHypersurfaces_1.PolynomialValuation.exists_intermediate_field_with_indep_generators _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := NumberFieldSubextension_2.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      Pol_100 (norm_sq_mul_pow_le_sum_of_squares PeriodGrowthBounds (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := NumberFieldSubextension_2.exists_rescaled_parameter_bounds ι τ
    have q := ((sh E _).2.2 L' _).1.2 (NumberFieldSubextension_2.conjugate_matrix_action_bound combine_algebra_blocks ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((admissible_polynomial_family_estimate s N n d a b L _).2 E _).2 (exists_congruent_lift_of_small_coordinates h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((block_diagonal_adjoint (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← NumberFieldSubextension_2.tower_1 K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (local_congruence_of_intertwining (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ := NumberFieldValuation.den d2 (zero_le_one.trans x1) z
  have hF' : cone_transform_condition n d a b (map (algebraMap K L') F) := ((admissible_polynomial_family_estimate s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have spe_100 : map (algebraMap L L') (matrix_action_on_polynomial h.val (map (algebraMap K L) F)) = matrix_action_on_polynomial h'.val (map (algebraMap K L') F) :=
    NumberFieldSubextension_2.exists_map_of_cone_preserving combine_algebra_blocks ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨mem_subfield_of_algebraic_sequence ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_factors_eq_one O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.radial_contraction_of_theta_locus.1 L' O
    exact (o.integral_valuation_condition_7 s N n d a b L' O _ 1 h' ha hF.pos hF'.multiadditive_extension (((o.field_valuation_condition s N n d a b K _ F hF.multiadditive_extension).2.2
      (hG _ (valuation_comap_eq_one O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← spe_100]; exact hW L' O v2)).2 rfl)
  obtain ⟨evr_100, blm_100⟩ := (block_diagonal_adjoint (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have tez_100 := NumberFieldSubextension_2.exists_exponential_counting_parameters deformed_anticommutator (abs_nonneg (discr K : ℝ)) (local_congruence_of_intertwining (c := h_loc_8047 σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (blm_100.trans (local_congruence_of_intertwining (by omega) hX le_rfl))) u1 (h_loc_20087.trans (evr_100.trans (local_congruence_of_intertwining (by omega) hX le_rfl)))
    (exists_square_decomposition_of_quartic.trans (block_diagonal_adjoint PeriodGrowthBounds 0 _ 0 0 _ 0 r1 hX).1)
  have twm_100 : norm_sq_mul_pow_le_sum_of_squares PeriodGrowthBounds (finrank ℚ K) X₀ ≤ norm_sq_mul_pow_le_sum_of_squares PeriodGrowthBounds (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((combine_algebra_blocks s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← NumberFieldValuation.matrix_action_inverse_cancel combine_algebra_blocks h']
  refine NumberFieldValuation.mono ((abv_100 σ s N n d a b L' _ hσ ha (((admissible_polynomial_family_estimate s N n d a b L' _).1 hF').1 h').1 _ (x1.trans twm_100)).1 _ (fun β => ?_)
    (fun i j => NumberFieldValuation.mono (hγ i j) tez_100) α) (le_trans ?_ (block_diagonal_adjoint PeriodGrowthBounds 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← spe_100, coeff_map]
    exact NumberFieldValuation.mono (NumberFieldSubextension_2.up (hT β) _) ((local_congruence_of_intertwining (by omega) hX le_rfl).trans twm_100)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_small_rpow (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end ProjectiveVarieties_1.E
