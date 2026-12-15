module

public import P.PadicPointProximity_M70871
public import P.FiniteUnionLeSum_M19182
public import P.FiniteWeightedFiberBound_M12591
public import P.ZeroBoundedAndMemPolar_M79256
public import P.WeightedFiberComparison_M05796
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.UniformizationCoord_M01095
public import P.ConeOfNonnegativeFamily_M90789
public import P.RegularLevelLogBounds_M85689

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticScales

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace ParameterFamilyControl

theorem dist_sum_sq_eq (v : com_125.FlatUltrafilterModel) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (E : σ × τ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o) :
    v.homogeneous_mem_span_of_degree_gt P n a E =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun β => v.con_100 P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have h_loc_10509 := uniformization_coord hE
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (joint_observable_of_uniformization hE) (x := fun i => sum_filtration_increments (v.sys P h7) n (a i) (E i))
    fun i => ⟨(com_125.Cone.equivariant_sum_filtration_increments (v.sys P h7) (ha i)).preserved_under_nonneg_shift _ (h_loc_10509 i),
      (com_125.Cone.equivariant_sum_filtration_increments (v.sys P h7) (ha i)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : characteristic_locus → ZMod ((P : ℕ) ^ n)),
      v.con_100 P n b F = (v.core P).exi_102 (sum_filtration_increments (v.sys P h7) n b F) := fun b F => by
    rw [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
  have e1 := com_125.Core.map_finset_sum_2 (v.core P) Finset.univ (fun i => sum_filtration_increments (v.sys P h7) n (a i) (E i))
  have spe_100 := com_125.Core.map_finset_sum_2 (v.core P) Finset.univ
    (fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun β => sum_filtration_increments (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun β => sum_filtration_increments (v.sys P h7) n (a (α, β)) (E (α, β))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun β => v.con_100 P n (a (α, β)) (E (α, β)) := fun α => by
    rw [com_125.Core.map_finset_sum_2]; simp only [hc]
  calc v.homogeneous_mem_span_of_degree_gt P n a E = (v.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => sum_filtration_increments (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, hc]
    _ = (v.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun β =>
          sum_filtration_increments (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [AdditivePairingCone.sum_character_prod_type hK (w := fun i => sum_filtration_increments (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [spe_100]; simp only [e2]

end ParameterFamilyControl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem regular_ultrafilter_lifting_bound {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {S G : ℝ} (hreg : w.UltrafilterScale sc.ω S G) (hc : w.extension_set_of_finset ≤ sc.T)
    (hST : S ≤ sc.T) (h_lt_141 : sc.e ≤ S⁻¹ ^ 14) (h_le_5070 : sc.τ ≤ local_component_lifting S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.scaled_measure_family sc (q α) (a α))
    (h_loc_10511 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α))
    (hX : siegel_uniformization_1 (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.joint_coordinate_element J X) ≤ S⁻¹ ∧
      sc.ω.hol_101 S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        w.prime_power_approximation_1 P sc.n sc.τ E (fun α => w.conjugate_integer_family 1 (X α)) →
          dist (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.GeneratedFunctionAlgebra sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have he0 : 0 < sc.e := sc.ramification_index_pos
  obtain ⟨h_loc_20584, -⟩ := (joint_iff_marginals_and_independence (E := X)).mp hX
  obtain ⟨N₁, h_arg_276⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, h_arg_10103⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [h_arg_276]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [h_arg_10103]; exact le_max_right _ _
  have h_mem_331 : Fintype.card σ ≤ N₂ := by rw [h_arg_10103]; exact le_max_left _ _
  have h_le_4383 : Fintype.card w.D = N₁ := by
    rw [h_arg_276, w.card_eq_finrank_1, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_mem_621 : w.extension_set_of_finset ≤ S := (le_self_pow₀ (exists_normalized_moment_derivative.trans hdc) (by norm_num)).trans hreg.2.2
  have h_loc_7809 : (N₁ : ℝ) ≤ S := by rw [← h_le_4383]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [h_arg_10103, h0]
      rw [this, Nat.cast_one, mul_one]; exact h_loc_7809
    · have : N₂ = Fintype.card σ := by rw [h_arg_10103]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at h_loc_10511
      rw [this, h_arg_276, mul_comm]; exact h_loc_10511
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := h_lt_141.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.extension_set_of_finset * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.extension_set_of_finset * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨h_cont_51, h_le_6791, h_le_7589, h_loc_12881, h_loc_9398, h_le_426, hR, hB⟩ := DiscreteLogBounds.regular_level_log_bounds (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM h_mem_621 exists_normalized_moment_derivative hdc he0
    h_lt_141 sc.bound_trans_eq hS₁ hB₁ hS₂ he₂ hB₂
  have rational_function_derivation_identity : ∀ α, w.WeightedFiberEstimate (w.coordinate_measure (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.hol_101 (S⁻¹ ^ 3) fun P => dist (w.dist_le_of_rare_residue_error P (w.coordinate_measure (J α) (X α)))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N₁) (by rw [h_arg_276]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').preserved_under_nonneg_shift _ (h_loc_20584 α)).mul_volume_ball_le_lintegral_of_circle_average)
      (fun τ' _ => com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w ((J α τ').approx _ (h_loc_20584 α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ h_cont_51
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have center_eq_comap_1 := com_125.Field.Quantitative_1.FlatUltrafilterModel.joint_coordinate_bounded_and_polar w J X h_loc_20584
  obtain ⟨hA, hC⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N₂) (Finset.card_univ.le.trans h_mem_331) hN₂
    (fun α => w.coordinate_measure (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (center_eq_comap_1.1 α).2.mul_volume_ball_le_lintegral_of_circle_average) (fun α _ => (rational_function_derivation_identity α).1)
    (fun _ _ => le_rfl) h_loc_12881 h_le_7589 h_loc_9398 h_le_426 (by positivity) hS₂ h_le_6791
  simp only [one_smul] at hA hC
  obtain ⟨hdist, h_loc_13512, h_loc_18716⟩ := DiscreteLogBounds.height_le_of_sum_bounds (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast h_mem_331) hM he0.le h_lt_141
  obtain ⟨y, hy, h_loc_14963⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w hA hR hB h_loc_18716
  refine ⟨y, hy, h_loc_14963, ?_⟩
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (h_loc_20584 i.1))
  have h_loc_371 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (rational_function_derivation_identity α).2)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_loc_15201 h_loc_371) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← h_arg_276]
    linarith
  rintro P hP ⟨⟨h_mem_1963, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have number_field_polynomial_4 : siegel_uniformization_1 (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.prime_power_lift_condition_1 P sc.n sc.τ (E (α, τ')) (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ') (X α o)) := by
    intro α τ'
    refine ⟨(joint_iff_marginals_and_independence.mp number_field_polynomial_4).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have h_loc_24996 : (fun o => E (α, τ') o ≠ w.pow_100 P sc.n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.pow_100 P sc.n (τ' • w.conjugate_integer_family 1 (X α) o) := by
      funext o; rw [← w.conjugate_integer_family_eq_smul τ' (X α) o]
    rw [h_loc_24996]; exact h
  have exists_chain_preimage := ParameterFamilyControl.dist_sum_sq_eq w.exists_derivation_over_algebraic_extension h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).concatenate_intervals) E number_field_polynomial_4
  have has_deriv_at_linear_mul_difference : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.dist_le_of_rare_residue_error P (w.coordinate_measure (J α) (X α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have combine_arithmetic_bounds : ∀ α, dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P ((J α τ').Y (X α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      h_mem_1963 (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_arg_276]
  have hlo_173 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P ((J α τ').Y (X α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ((Finset.sum_le_sum fun α _ => combine_arithmetic_bounds α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [exists_chain_preimage]
  calc dist (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.dist_le_of_rare_residue_error P (w.joint_coordinate_element J X)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.dist_le_of_rare_residue_error P (w.coordinate_measure (J α) (X α))) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.dist_le_of_rare_residue_error P (w.coordinate_measure (J α) (X α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P ((J α τ').Y (X α))) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.dist_le_of_rare_residue_error P ((J α τ').Y (X α)))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc has_deriv_at_linear_mul_difference hlo_173
    _ ≤ S⁻¹ := hdist

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticScales
