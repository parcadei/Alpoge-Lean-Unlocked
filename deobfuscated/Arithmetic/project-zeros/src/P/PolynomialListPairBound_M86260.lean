module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.GaloisFieldMeasureCondition_M09036
public import P.FiniteBoxEstimate_M69988
public import P.WittCoordinateEstimateOfHouseBound_M12757
public import P.ExpFactorLeScaleSq_M06293

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field
open com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.PlaceIntegration_1 ExtendedRiemannHypothesis_1.GaloisMeasure_9

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev pair_index_type {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def extended_pair_modulus {ι : Type} (q : ι → ℕ) (x y : ι) : pair_index_type x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance pair_modulus_ne_zero {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : pair_index_type x y ⊕ Unit) :
    NeZero (extended_pair_modulus q x y γ) := by
  cases γ <;> simp only [extended_pair_modulus, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def transform_galois_weights {ι : Type} [DecidableEq ι] (a : ι → galois_weight_type L) (x y : ι) : ι → galois_weight_type L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem polynomial_list_pair_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → PolynomialListBounds L) (a : ι → galois_weight_type L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.preserves_product_and_polynomial →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.exists_multiple_of_eigenvalue_mem (F (i₀ + 1)) → a y = E.exists_multiple_of_eigenvalue_mem (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.RelativeDifferentialPointData m 0 Q →
      (∀ z, E.EncodingSizeBounds m (a z) (q z)) → E.EncodingSizeBounds m (a y) (q x) → E.EncodingSizeBounds m (a x) (q y) → E.coordinate_extension_condition X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : GaloisAction.ResidueMeasureParameters E.w (RationalUltrascale.depth E.sc m) E.g E.nat_matrix_to_real (pair_index_type x y) (∀ z : pair_index_type x y, mem_of_coordinate_extension E.w.D (q z.1))
          (mem_of_coordinate_extension E.w.D (q y)) (q x) (extended_pair_modulus q x y) C E.S,
        D.integer_index_set.X = X x ∧ D.Y = X y ∧ D.integer_index_set.T₀ = (fun o (z : pair_index_type x y) => X z.1 o) ∧ D.integer_index_set.T₁ = X y ∧
        D.integer_index_set.fin_100 = E.g.β ∧ D.integer_index_set.τ = τ ∧ D.lo = E.measure_scale_2 j₁ ∧ D.hi = E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.measure_constant_1 = galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F (i₀ + 1))) ∧
        D.measure_normalization_constant = galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F i₀)) ∧
        D.mem_span_variables_of_constant_coeff_zero = galois_weight_bound_2 m (a x) + ∑ z : pair_index_type x y, galois_weight_bound_2 m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.SquareCornerBounds u (E.residue_family_element a q (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)))) ∧
        D.residue_measure_condition_at (E.residue_family_element (transform_galois_weights a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, h_arg_3960⟩ := ExtendedRiemannHypothesis_1.GaloisAction.finite_coordinate_approximation hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E h_loc_852 ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 h_loc_17113 hmn hxy hj hF h_monic_9 hax hay h_lt_1225 h_loc_6467
    hqz h_le_8100 h_loc_15316 h_arg_14469 hfxy blo_104 hFs adjoint_intertwiner_rigidity h_loc_16043 h_le_3236 hinj hneg h_loc_2879
  obtain ⟨hcR, hZc, -⟩ := h_loc_852
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have h_loc_4571 : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ map_zeta_ratio hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using h_loc_4571 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (card_sq_le_scale E).trans hZT
  have h_loc_10830 : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (h_loc_4571 κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (card_sq_le_scale E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := h_loc_4571 _ (by omega)
  have hn' : (RationalUltrascale.depth E.sc m).n = m := RationalUltrascale.depth_index hm1 hmn
  have h_loc_15467 : E.w.ball_scale_condition E.nat_matrix_to_real (RationalUltrascale.depth E.sc m) E.g := E.log_terms_le_fractional_powers
  have h_loc_7573 : 2 ≤ E.nat_matrix_to_real := by omega
  have h_le_8434 : c₂ ≤ E.nat_matrix_to_real := by omega
  have h_le_1699 : 1 ≤ E.g.β := (one_le_pow₀ pol_110).trans E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h_loc_8098 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_le_6179 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.log_terms_le_fractional_powers.1.2.2.2.2.1
  have h_le_1780 : 1 ≤ E.sc.lo := (one_le_pow₀ h_loc_8098).trans h_le_6179
  have h_le_468 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.lower_scale_sq_le_prime_pow
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold BlowupSequenceOpenCover.Υ BlowupSequenceOpenCover.P; push_cast; rfl
    rw [hc]
    nlinarith
  have h_le_6670 : (1 : ℝ) ≤ E.Υ := h_le_1780.trans h_le_468
  have h_le_8080 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ (E.Υ : ℝ) ^ 2 := h_le_6179.trans (h_le_468.trans (by nlinarith))
  have h_mem_1528 := scale_y_nonneg_1 E
  have h_le_4850 : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ Q :=
    (mul_le_mul_of_nonneg_left h_le_8080 (pow_nonneg h_mem_1528 _)).trans h_le_8100.1
  have h_loc_1783 : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, h_loc_6467]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_le_6670)
    · rw [hqz z hz]
  have log_height_le_of_size_bound : ∀ z, (RationalUltrascale.depth E.sc m).Y ^ (RationalUltrascale.depth E.sc m).n * (E.g.β * (RationalUltrascale.depth E.sc m).T) ^ E.nat_matrix_to_real ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (RationalUltrascale.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨h_le_4850.trans (h_loc_1783 z), (h_loc_15316 z).2.2.2.2.2⟩
  have h_le_3490 : E.sc.T ^ E.nat_matrix_to_real ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_1699) _).trans h_le_8080
  have hN : (q y : ℝ) * (RationalUltrascale.depth E.sc m).T ^ E.nat_matrix_to_real ≤ q x := by
    rw [hqz y hxy.symm, h_loc_6467]; push_cast
    exact mul_le_mul_of_nonneg_left h_le_3490 (Nat.cast_nonneg _)
  have h_mem_1067 : ∀ z, galois_weight_type.power_series_evaluation_condition E.g (RationalUltrascale.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (h_loc_15316 z).2.2.2.1
  have h_loc_19672 : ∀ j : ℕ, E.g.β ≤ E.measure_scale_2 j := beta_le_measure_scale_1 E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact eigenvalue_mem_successive_levels E hj hF k μ
  have weight_difference_bound : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (RationalUltrascale.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := weight_difference_support E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self h_ne_zero_1056.le (one_le_pow₀ pol_110), (h_loc_19672 j₁).trans (real_slice_bounds E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact eigenvalue_condition_eq_of_extension E hF h
  have h_le_7842 : (Fintype.card (ultrafilter_pair_space E.w q x y) : ℝ) ≤ Real.exp (RationalUltrascale.depth E.sc m).T :=
    single_exception_card_bound E h_le_8100 hqz hι (h_loc_4571 _ (by omega))
  have h_le_5321 : (Fintype.card (mem_of_coordinate_extension E.w.D (q y)) : ℝ) ≤ Real.exp (RationalUltrascale.depth E.sc m).T :=
    card_coordinate_extension_le_exp (h_loc_15316 y).2.2.2.2.2
  let integer_index_set := galois_pair_weight_condition E.w (RationalUltrascale.depth E.sc m) E.g E.nat_matrix_to_real q X x y hxy a τ E.g.β h_loc_15467 h_loc_7573 hcard h_mem_1067 le_rfl
    (le_mul_of_one_le_right h_ne_zero_1056.le (one_le_pow₀ pol_110)) hint weight_difference_bound heq blo_104 h_le_7842 h_le_5321 log_height_le_of_size_bound hN
  have hle_130 : 0 < E.measure_scale_2 j₁ := by linarith [h_loc_19672 j₁]
  have h_loc_12016 : E.measure_scale_2 j₁ ≤ E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant :=
    le_mul_of_one_le_right hle_130.le (Real.one_le_exp (arithmetic_measure_constant_bounds E).1.le)
  have hhi : E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant ≤ E.g.β * (RationalUltrascale.depth E.sc m).T ^ 2 := exp_factor_le_scale_sq E hj hZT
  have h_mem_156 : integer_index_set.NumberFieldApproximationData (E.measure_scale_2 j₁) (E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact real_slice_bounds E (weight_difference_support E hj hF h).1
  have finite_group_eq : (2 : ℝ) ≤ Fintype.card C := by
    have integral_finset : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have h_loc_12721 : E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant / E.measure_scale_2 j₁ ≤
      Fintype.card C * (1 - 1 / (RationalUltrascale.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ hle_130.ne']
    exact exp_measure_constant_le E finite_group_eq
  have h_loc_11157 : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have h_le_6345 : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := by
      have h_le_239 := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have h_loc_9582 : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ h_le_1699 (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul h_loc_9582 hb h_ne_zero_1056.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := pow_le_pow_right₀ h_loc_8098 (by omega)
    rw [hqz y hxy.symm, h_loc_6467]; push_cast
    exact mul_le_mul_of_nonneg_left (h_le_6345.trans h_le_8080) (Nat.cast_nonneg _)
  obtain ⟨D, h_arg_3412, hDF, h_le_7121, h_le_828, h_arg_5847, h_arg_4905⟩ := h_arg_3960 E.nat_matrix_to_real h_le_8434 E.w (RationalUltrascale.depth E.sc m) E.g h_loc_15467
    (FiniteSystemHypotheses x y) (ultrafilter_pair_space E.w q x y) (mem_of_coordinate_extension E.w.D (q y)) (q x) (lattice_pair_height_data q x y) integer_index_set Fs hFs E.cp E.p E.S
    (E.measure_scale_2 j₁) (E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant) (h_loc_19672 j₁) h_loc_12016 hhi h_mem_156 C h_loc_12721 c₀ ul adjoint_intertwiner_rigidity h_loc_16043 h_le_3236 hinj
    hneg h_loc_2879
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, h_le_7121, h_le_828, h_arg_5847, h_arg_4905, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_arg_3412]; rfl
  · show D.integer_index_set.U (.inr ()) = X y
    rw [h_arg_3412]; rfl
  · rw [h_arg_3412]; rfl
  · rw [h_arg_3412]; rfl
  · rw [h_arg_3412]; rfl
  · rw [h_arg_3412]; rfl
  · unfold GaloisAction.ResidueMeasureParameters.measure_constant_1
    rw [h_arg_3412, hn', ← hax]
    rfl
  · unfold GaloisAction.ResidueMeasureParameters.measure_normalization_constant
    rw [h_arg_3412, hn', ← hay]
    rfl
  · unfold GaloisAction.ResidueMeasureParameters.mem_span_variables_of_constant_coeff_zero GaloisAction.ResidueMeasureParameters.measure_constant_1
    rw [h_arg_3412, hn']
    rfl
  · intro u hu
    have hU := finite_box_estimate E blo_104 hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.conjugate_integer_family 1 (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o), hUx.1.comp (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1)), ?_, ?_⟩
    · rw [h_arg_3412]
      exact witt_coordinate_estimate_of_house_bound E blo_104 hxy u hu hd h_loc_11157
    · have h1 := encoding_size_family_bound_1 E a q _ h_loc_10830 h_loc_15316 hU
      have h2 := polynomial_family_residue_bound E hm1 hmn hxy a (fun z => (h_loc_15316 z).2.2.2.1) h1
      have hV : (fun α : Option (FiniteSystemHypotheses x y ⊕ Unit) =>
          α.elim (E.w.conjugate_integer_family 1 (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)) fun γ => E.w.conjugate_integer_family 1 (integer_index_set.U γ)) =
          fun β => E.w.conjugate_integer_family 1 (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o)
            (split_two_indices x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [split_two_indices]
        · simp [split_two_indices, integer_index_set, galois_pair_weight_condition, coordinate_extension, Function.update_of_ne γ.2.1]
        · cases u'; simp [split_two_indices, integer_index_set, galois_pair_weight_condition, coordinate_extension, Function.update_of_ne hxy.symm]
      rw [h_arg_3412]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold GaloisAction.ResidueMeasureParameters.residue_measure_condition_at
    rw [h_arg_3412]
    have h_loc_4263 : ∀ z, E.EncodingSizeBounds m (transform_galois_weights a x y z) (q z) := by
      intro z
      unfold transform_galois_weights
      split_ifs with hzx hzy
      · rw [hzx]; exact h_arg_14469
      · rw [hzy]; exact hfxy
      · exact h_loc_15316 z
    have h_loc_20584 : ∀ z, siegel_uniformization_1 (X z) := fun z => ArithmeticMeasureData.ArithmeticIntegration_2.siegel_uniformization_apply E.w X blo_104 z
    have h1 := encoding_size_family_bound_1 E (transform_galois_weights a x y) q X h_loc_10830 h_loc_4263 h_loc_20584
    have h2 := polynomial_family_residue_bound E hm1 hmn hxy (transform_galois_weights a x y) (fun z => (h_loc_4263 z).2.2.2.1) h1
    have ha : integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, integer_index_set.τ) (some (.inr ()), integer_index_set.τ) =
        fun i => transform_galois_weights a x y (split_two_indices x y hxy i.1) i.2 := by
      funext p
      exact split_indices_swap a hxy τ heq p
    have hV : integer_index_set.V = fun β => E.w.conjugate_integer_family 1 (X (split_two_indices x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
