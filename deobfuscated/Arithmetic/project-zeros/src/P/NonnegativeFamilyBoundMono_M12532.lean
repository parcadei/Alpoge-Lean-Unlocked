module

public import P.SmallRangeSequence_M22798
public import P.FiniteUnionLeSum_M19182
public import P.FiniteWeightedFiberBound_M12591
public import P.ProjectionSumEqZero_M98436
public import P.WeightedFiberComparison_M05796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FieldDistribution_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem nonnegative_family_bound_mono {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : nonnegative_function_family_bound n b) (hn : n ≤ n') : nonnegative_function_family_bound n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem fiber_card_mul_image_card_le : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.card_eq_finrank_1, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem card_div_lower_scale_le {sc : RationalUltrascale} {c : ℕ} {B : ℝ} {m : ℕ} {a : galois_weight_type L} (hc : 1 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, hW⟩, h_mem_374⟩, -, -⟩ := ha
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW
  have hT := sc.hundred_le_thirtieth_power
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := h_mem_374.2.2
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have hcc : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have hβ : sc.T ≤ g.β := hme_102.trans h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) pol_110
  have h_le_7391 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_mem_2083 (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := h_le_7391.trans h_le_6179
  have hle_130 : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ hle_130]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ h_ne_zero_1056.ne'
  have h_le_4907 := sc.tau_pos
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul h_mem_1684 hlo (by positivity) h_le_4907.le
  linarith


theorem one_le_lower_scale {sc : RationalUltrascale} {c : ℕ} {B : ℝ} {m : ℕ} {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ pol_110)).trans h_le_6179

theorem equivariant_arithmetic_family_bound {sc : RationalUltrascale} {c : ℕ} {B : ℝ} (R : EquivariantArithmeticFamily w sc c B) {m q n : ℕ} [NeZero q]
    {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) (hn : n ≤ m)
    {valuation_filtration_piece block_fractional_action e₁ lie_adjoint_matrix τ₁ ε₁ : ℝ} {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (h_arg_13420 : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (h_loc_21451 : ∀ τ, (h_arg_13420 τ).mul_volume_ball_le_lintegral_of_circle_average = 0) (happ : ∀ τ, w.WeightedFiberEstimate (h_arg_13420 τ) valuation_filtration_piece block_fractional_action e₁)
    (hnm : ∀ τ, w.IndexedClassPresentation sc.ω n (a τ) τ X (h_arg_13420 τ) lie_adjoint_matrix τ₁ ε₁)
    (hst : ∀ τ, nonnegative_function_family_bound n (a τ)) (hR1 : 1 ≤ valuation_filtration_piece) (hB0 : 0 ≤ block_fractional_action) (he₁ : 0 < e₁) (h_arg_10885 : e₁ ≤ 1)
    (heN : 0 ≤ lie_adjoint_matrix) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ HeightAxioms S : ℝ}
    (h_loc_5334 : S₀ = (Fintype.card w.D : ℝ) * (valuation_filtration_piece + 2))
    (h_loc_19150 : HeightAxioms = (Fintype.card w.D : ℝ) * block_fractional_action +
      w.extension_set_of_finset * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (h_cont_51 : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * HeightAxioms) / sc.e ^ 3 ≤ sc.ω.Λ)
    (h_le_6791 : (Fintype.card w.D : ℝ) * (HeightAxioms + sc.G + w.extension_set_of_finset * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => h_arg_13420 τ) (R.pow_100 a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * lie_adjoint_matrix + 13 * sc.e := by
  classical
  have h_diff_5 := card_div_lower_scale_le hc ha
  have h_le_1780 := one_le_lower_scale ha
  obtain ⟨g, h_loc_2635, -, -⟩ := ha.2.2
  have hω : w.GeneratedFunctionAlgebra sc.ω := h_loc_2635.2.2.1.generated_algebra_of_ideal_bounds
  have hcard := fiber_card_mul_image_card_le (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.one_le_card_domain
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [h_loc_19150] at h_cont_51
  obtain ⟨h_loc_15843, h_loc_189⟩ := w.finite_weighted_fiber_bound Finset.univ hcard hN (fun τ => h_arg_13420 τ) (fun _ => 1) sc.ω hω
    (fun τ _ => h_loc_21451 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ h_arg_10885 he
    h_loc_5334 h_cont_51
  simp only [one_smul] at h_loc_15843 h_loc_189
  rw [← h_loc_19150] at h_loc_15843
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_lift_condition_1 P n τ₁ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ) (X o)) →
      dist (w.dist_le_of_rare_residue_error P (h_arg_13420 τ)) (w.exists_derivation_over_algebraic_extension.con_100 P n (a τ) E) ≤ lie_adjoint_matrix)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at h_loc_15201
  have trace_bound_of_entry_bounds := R.parameter_estimate (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, h_loc_8922⟩ := trace_bound_of_entry_bounds
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_15201 h_loc_189) h_loc_8922
  have h_lt_1122 : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index ha.1 ha.2.1
  have hnn' : n ≤ (RationalUltrascale.depth sc m).n := by rw [h_lt_1122]; exact hn
  have h_loc_14222 : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.hol_101 ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => h_arg_13420 τ)) (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * lie_adjoint_matrix + 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 ?_ ?_
    · have := mul_le_mul_of_nonneg_right h_loc_14222 hε0
      linarith
    rintro P h_loc_14536 ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.GermExpressionBound := hω h_loc_14536
    haveI : NeZero ((P : ℕ) ^ (RationalUltrascale.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ sc.Y ^ m := by
      rw [h_lt_1122]; exact pow_le_pow_left₀ hP0.le h_loc_19448 m
    have h_le_7649 : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) h_mem_1963
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have tangent_size_one_of_height_axioms : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_loc_3991 : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have h_le_5808 : siegel_uniformization_1 fun o (_ : Unit) => X o :=
      Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, h_loc_22855, h_loc_16582⟩ := w.large_modulus_coordinate_estimate (ν := Unit) hSp (RationalUltrascale.depth sc m).n (q := fun _ => q) q h_loc_3991
      (fun _ => le_rfl) (fun _ => X) h_le_5808
    have h_loc_12803 : siegel_uniformization_1 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert h_loc_22855
    have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ tan_101 (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n * sc.lo ≤ q := by nlinarith
      have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨h_loc_22855, fun α τ' => (h_loc_16582 α τ').trans (hlo_101.trans h_diff_5)⟩
    simp only [one_smul, Finset.univ_unique, finset_sum_character_singleton] at hy
    have h_loc_7690 : ∀ α : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a α.2) :=
      fun α => nonnegative_family_bound_mono (hst α.2) hnn'
    have hci : (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ))) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a α.2) (E α) :=
      w.uniformization_of_coordinate_family P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) h_loc_7690 E h_loc_12803
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have outside_exceptional_primes : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.dist_le_of_rare_residue_error P (h_arg_13420 τ)) (w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ))) ≤ lie_adjoint_matrix := by
      intro τ
      have h_mem_1119 : siegel_uniformization_1 (E ((), τ)) := com_125.uniformization_coord h_loc_12803 ((), τ)
      have number_field_polynomial_4 : siegel_uniformization_1 (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) n ∘ E ((), τ)) :=
        h_mem_1119.comp (residue_map_of_le (p := (P : ℕ)) hnn')
      have h_loc_10644 : ∀ o, E ((), τ) o = w.pow_100 P (RationalUltrascale.depth sc m).n (τ • w.conjugate_integer_family 1 X o) →
          (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) n ∘ E ((), τ)) o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ) (X o)) := by
        intro o h
        have e : τ • w.conjugate_integer_family 1 X o = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ) (X o) := (w.conjugate_integer_family_eq_smul τ X o).symm
        simp only [Function.comp_apply, h, e, Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error]
        rw [ZMod.natCast_val, ← w.power_basis_bound_compatibility hSp hnn', ZMod.castHom_apply]
      have hpr : thi_100 (fun o => (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) n ∘ E ((), τ)) o ≠ w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ) (X o))) ≤
          thi_100 (fun o => E ((), τ) o ≠ w.pow_100 P (RationalUltrascale.depth sc m).n (τ • w.conjugate_integer_family 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (h_loc_10644 o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ)) =
          w.exists_derivation_over_algebraic_extension.con_100 P n (a τ) (Ari_102.PrimeLocalAnalysis.dist_le_of_rare_residue_error (P : ℕ) n ∘ E ((), τ)) := by
        unfold com_125.FlatUltrafilterModel.con_100
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(com_125.Cone.filtration_sum_descends (w.exists_derivation_over_algebraic_extension.sys P h7) (hst τ) hnn' h_mem_1119).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨number_field_polynomial_4, hpr.trans ((h_loc_16582 () τ).trans (hlo_101.trans hτ))⟩
    have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => w.dist_le_of_rare_residue_error P (h_arg_13420 τ))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * lie_adjoint_matrix := by
      refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.dist_le_of_rare_residue_error P (h_arg_13420 τ))
            (w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, lie_adjoint_matrix := Finset.sum_le_sum fun τ _ => outside_exceptional_primes τ
        _ ≤ (Fintype.card w.D : ℝ) * lie_adjoint_matrix := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h_loc_14222 heN
    have hy' : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ)))
        (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.dist_le_of_rare_residue_error P (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => h_arg_13420 τ))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => w.dist_le_of_rare_residue_error P (h_arg_13420 τ))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n (a τ) (E ((), τ)))
      (w.dist_le_of_rare_residue_error P (R.pow_100 a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [h_loc_5334]; positivity
  have hne_106 : 0 ≤ sc.G := by linarith
  have h_lt_1189 : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.weighted_fiber_comparison (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * lie_adjoint_matrix + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) h_loc_15843 hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have polynomial_relation_iff : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FieldDistribution_1
