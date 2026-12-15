module

public import P.WeightFiltrationZero_M91226
public import P.EquivariantResidueCondition_M42600
public import P.OneLeCardDomain_M79289
public import P.UniformCompInjective_M28357
public import P.ExistsChainApproximationExponent_M37773

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction com_125.Field.IntegralBasisPrimeParameters

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def integral_basis_prime_data {w : FlatUltrafilterModel L} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (j : ℕ) (hj : j < G.N) : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset :=
  { G with
    R := G.admissible_parameter_pair j
    admissible_parameter_pair := fun i => if i = j then G.R else G.admissible_parameter_pair i
    eventually_norm_sub_fderiv_le_second_variable := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := FiniteMeasureModels.siegel_uniformization_comp_equiv G.eventually_norm_sub_fderiv_le_second_variable
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, finite_of_separating_valuations⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, finite_of_separating_valuations⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have h_loc_702 : i = J := Fin.ext hi
        simp [hi, h_loc_702]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have h_loc_702 : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, h_loc_702] }

theorem galois_compatibility_restrict {w : FlatUltrafilterModel L} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset} {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L}
    {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) (j : ℕ) (hj : j < G.N) :
    GaloisPrimeCompatibility w (integral_basis_prime_data G j hj) c sc g p₀ scaled_pair_sum :=
  ⟨hF.log_terms_le_fractional_powers, hF.base_prime_eq, hF.galois_compatibility_2, hF.modulus_le_two_mul_pow, hF.card_le, hF.prime_power_scale_le, hF.residue_condition, hF.exists_uniform_witt_lifts, hF.scaled_product_le_1, hF.size_le⟩

theorem permutation_frame_bound {c₀ : ℕ} {w : FlatUltrafilterModel L} {cp : LocallyPermutationInducedMap w.toExt} {p₀ : PadicComplexValuation L} {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀}
    (hR : equivariant_residue_condition_2 c₀ w S) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset} {m : ℕ}
    {C : GaloisBallFamily g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : GaloisPrimeCompatibility w G c₀ sc g p₀ scaled_pair_sum) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.galois_approximation_condition sc (conjugate_basis_weights G C k) (G.split_augmented_family G.exi_138 k (w.conjugate_integer_family 1 (G.X k))) x →
        w.galois_approximation_condition sc (conjugate_basis_weights G C k) (G.split_augmented_family G.exi_138 k (G.exi_138 k)) x' →
        dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.galois_approximation_condition sc (conjugate_basis_weights G C k) (G.split_augmented_family (coordinate_lift w G c' G.R) k (w.conjugate_integer_family 1 (G.X k))) x →
        w.galois_approximation_condition sc (conjugate_basis_weights G C k) (G.split_augmented_family (coordinate_lift w G c' G.R) k ((coordinate_lift w G c' G.R) k)) x' →
        dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have lie_adjoint_matrix : G.n - G.insert_pivot_index k none = G.n - 1 - k + 1 := by simp only [IntegralBasisPrimeParameters.insert_pivot_index]; omega
  have h_loc_17283 : G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants)) = G.n - 1 - k := by simp only [IntegralBasisPrimeParameters.insert_pivot_index, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.base_prime_eq]
  have h_le_7061 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.modulus_le_two_mul_pow
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.insert_pivot_index k none) (scaled_pair_sum (G.n - 1 - k))).f i =
        (C.S (G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants))) (scaled_pair_sum (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [lie_adjoint_matrix, h_loc_17283, C.siegel_generator_step_pow _ hr i, if_pos ⟨h1, h2⟩]
  have exists_norm_reduction : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.insert_pivot_index k none) (scaled_pair_sum (G.n - 1 - k))).f i =
        (C.S (G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants))) (scaled_pair_sum (G.n - 1 - k))).f i := by
    intro i h
    rw [lie_adjoint_matrix, h_loc_17283, C.siegel_generator_step_pow _ hr i, if_neg (by omega), add_zero]
  have h_mem_156 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.weight_sequence_bounds _ hr
  have h_mem_592 : ∀ τ', τ' ≠ scaled_pair_sum (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.insert_pivot_index k none) τ').f i = (C.S (G.n - G.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants))) τ').f i := by
    intro τ' hτ' i
    rw [lie_adjoint_matrix, h_loc_17283, C.integer_data_eq_1 _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.insert_pivot_index k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.valuation_eval_le_one _ _ _).trans hm
  have h_loc_22390 : p₀.1.ι (scaled_pair_sum (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_loc_24386 : ∀ Y : characteristic_locus → 𝓞 L, thi_100 (fun o => w.conjugate_integer_family 1 (G.X k) o ≠ w.conjugate_integer_family 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun o h => h (by simp)]
    linarith [sc.tau_pos]
  have h_loc_3155 : Loc (w.conjugate_integer_family 1 (G.X k)) :=
    (ArithmeticGaloisAction_1.uniformization_extend_coordinate G hk).1.comp (fun t => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) t.1)
  have h_loc_1905 := ArithmeticGaloisAction_1.uniformization_extend_coordinate G hk
  have h_loc_21911 : p₀.1.ι (scaled_pair_sum (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : scaled_pair_sum (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (scaled_pair_sum (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (prime_field_alg_closure p₀.1.P) (p₀.1.P : ℕ), hF.base_prime_eq]
    exact dvd_pow_self _ (by have := G.one_le_exponent; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have h_loc_7888 : ∀ v : characteristic_locus → 𝓞 L,
        G.split_augmented_family G.exi_138 k v = fun α => α.elim v fun γ => w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_residue_coordinates G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArithmeticGaloisAction_1.integral_coordinate_skip_index G hk (.inl a)).symm
      · exact (ArithmeticGaloisAction_1.integral_coordinate_skip_index G hk (.inr j)).symm
    have h_loc_16806 : Loc (G.exi_138 k) := by
      rw [← G.reconstruct_basis_coordinates_mod hk.le]
      exact (G.uniform_basis_coordinates hk.le).1.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1))
    have h_loc_14750 : thi_100 (fun o => G.exi_138 k o ≠ w.conjugate_integer_family 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_residue_coordinates G k (.inr eventually_eq_of_equal_invariants)) o) ≤ sc.τ / 4 := by
      have e : w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_residue_coordinates G k (.inr eventually_eq_of_equal_invariants)) = G.exi_138 (k + 1) := by
        show (fun ω => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (ArithmeticGaloisAction_1.split_residue_coordinates G k (.inr eventually_eq_of_equal_invariants) ω)) = _
        rw [ArithmeticGaloisAction_1.integral_coordinate_skip_index G hk]
        simp only [ArithmeticGaloisAction_1.exists_common_coordinate_indexing, Sum.elim_inr, hj0, add_zero, IntegralBasisPrimeParameters.integral_coordinate_family]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.minor_average_bound hk).trans (GaloisOrbit_1.card_div_scale_le_quarter hF)
    rw [h_loc_7888] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.log_terms_le_fractional_powers h_le_7061 (Fin k) (Fin (G.n - k)) eventually_eq_of_equal_invariants hcard (scaled_pair_sum (G.n - 1 - k))
      (fun i => C.S (G.n - G.insert_pivot_index k i.1) i.2) (fun _ _ => C.residue_field_map_factorization_1 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_norm_reduction h_mem_156 h_mem_592
      (G.MonotoneOrbitBounds k) (ArithmeticGaloisAction_1.split_index_type G k) (ArithmeticGaloisAction_1.split_fiber_type G k) (G.X k) (ArithmeticGaloisAction_1.low G k) (ArithmeticGaloisAction_1.high G k)
      (GaloisOrbit_1.card_split_index_le_exp hF k) (GaloisOrbit_1.card_split_fiber_le_exp hF k) h_loc_1905
      (ArithmeticGaloisAction_1.split_coordinate_depth G k) (ArithmeticGaloisAction_1.split_residue_coordinates G k) (ArithmeticGaloisAction_1.split_residue_uniformization G hk) (ArithmeticGaloisAction_1.split_inl_related_low G hk)
      (ArithmeticGaloisAction_1.split_inr_related_high G hk) (fun γ => ⟨GaloisOrbit_1.split_coordinate_depth_lower_bound hF hk γ, GaloisOrbit_1.card_mul_log_split_coordinate_depth_le hF hk γ⟩)
      (fun P hP => GaloisOrbit_1.exists_prime_power_approximation hF hk hP) (GaloisOrbit_1.first_right_depth_scaled_le hF hk eventually_eq_of_equal_invariants hj0) (GaloisOrbit_1.card_mul_log_orbit_le hF k)
      0 ((G.s : ℕ) : 𝓞 L) h_loc_22390 h_loc_21911 (GaloisOrbit_1.log_one_add_house_zero_le hF) (GaloisOrbit_1.log_house_scalar_le hF hk)
      (w.conjugate_integer_family 1 (G.X k)) (G.exi_138 k) h_loc_3155 h_loc_16806 (h_loc_24386 _) h_loc_14750 x x' hx hx'
  · have vS : ∀ v : characteristic_locus → 𝓞 L, G.split_augmented_family (coordinate_lift w G c' G.R) k v =
        fun α => α.elim v fun γ => w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArithmeticGaloisAction_1.prime_coordinate_skip_index G hc' hk (.inl a)).symm
      · exact (ArithmeticGaloisAction_1.prime_coordinate_skip_index G hc' hk (.inr j)).symm
    have logarithmic_error_bound_1 : coordinate_lift w G c' G.R k = G.small (G.witt_root_polynomial_bounds c') k := by
      simp only [coordinate_lift, if_neg (show k ≠ G.n by omega)]
      rfl
    have h_loc_20002 : Loc (G.small (G.witt_root_polynomial_bounds c') k) := by
      rw [← G.small_set_preimage hc' hk]
      exact (G.small_basis_coordinates_mod hc' hk).1.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1))
    have h_loc_24088 : p₀.1.ι (scaled_pair_sum (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.galois_compatibility_2 k hk
      · rw [smul_mul', map_mul, hF.galois_compatibility_2 k hk, zero_mul]
    have h_loc_14960 : thi_100 (fun o => G.small (G.witt_root_polynomial_bounds c') k o ≠ w.conjugate_integer_family 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k (.inr eventually_eq_of_equal_invariants)) o) ≤
        sc.τ / 4 := by
      have e : w.conjugate_integer_family 1 (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k (.inr eventually_eq_of_equal_invariants)) = G.integral_prime_coordinate c' k (k + 1) := by
        show (fun ω => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k (.inr eventually_eq_of_equal_invariants) ω)) = _
        rw [ArithmeticGaloisAction_1.prime_coordinate_skip_index G hc' hk]
        simp only [ArithmeticGaloisAction_1.exists_common_coordinate_indexing, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (ResidueSums.event_functional_mono fun o h => ?_) ((G.adjoint_residual_sum_le_inv hc' hk).trans (GaloisOrbit_1.inv_auxiliary_parameter_le hF))
      by_cases h1 : k + 1 < G.n
      · simp only [IntegralBasisPrimeParameters.integral_prime_coordinate, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [IntegralBasisPrimeParameters.integral_prime_coordinate,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.witt_root_polynomial_bounds c') (k + 1) o = (c' : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (G.R o) := by
          simp only [IntegralBasisPrimeParameters.small, show G.n - (k + 1) = 0 by omega, IntegralBasisPrimeParameters.backward_lift, IntegralBasisPrimeParameters.witt_root_polynomial_bounds]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [logarithmic_error_bound_1] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.log_terms_le_fractional_powers h_le_7061 (Fin k) (Fin (G.n - k)) eventually_eq_of_equal_invariants hcard (scaled_pair_sum (G.n - 1 - k))
      (fun i => C.S (G.n - G.insert_pivot_index k i.1) i.2) (fun _ _ => C.residue_field_map_factorization_1 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_norm_reduction h_mem_156 h_mem_592
      (G.MonotoneOrbitBounds k) (ArithmeticGaloisAction_1.split_index_type G k) (ArithmeticGaloisAction_1.split_fiber_type G k) (G.X k) (ArithmeticGaloisAction_1.low G k) (ArithmeticGaloisAction_1.high G k)
      (GaloisOrbit_1.card_split_index_le_exp hF k) (GaloisOrbit_1.card_split_fiber_le_exp hF k) h_loc_1905
      (ArithmeticGaloisAction_1.split_index G k) (ArithmeticGaloisAction_1.split_integral_residue_coordinates G c' k) (ArithmeticGaloisAction_1.shifted_split_residue_uniformization G hc' hk)
      (ArithmeticGaloisAction_1.shifted_split_inl_related_low G c' hk) (ArithmeticGaloisAction_1.shifted_split_inr_related_high G c' hk)
      (fun γ => ⟨GaloisOrbit_1.split_index_lower_bound hF hk γ, GaloisOrbit_1.card_mul_log_split_index_le hF hk γ⟩)
      (fun P hP => GaloisOrbit_1.exists_galois_prime_power_approximation hF hc' hk hP) (GaloisOrbit_1.first_right_index_scaled_le hF hk eventually_eq_of_equal_invariants hj0) (GaloisOrbit_1.card_mul_log_orbit_le hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) h_loc_22390 h_loc_24088 (GaloisOrbit_1.log_one_add_house_zero_le hF)
      (GaloisOrbit_1.log_house_adjusted_factor_le hF hk hc')
      (w.conjugate_integer_family 1 (G.X k)) (G.small (G.witt_root_polynomial_bounds c') k) h_loc_3155 h_loc_20002 (h_loc_24386 _) h_loc_14960 x x' hx hx'

theorem galois_extension_family_estimate (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (cp : LocallyPermutationInducedMap w.toExt) (p₀ : PadicComplexValuation L)
    (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (m : ℕ)
    (C : GaloisBallFamily g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B),
    1 ≤ m → m ≤ sc.n → equivariant_residue_condition_2 c₀ w S → GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum →
    (∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r)) →
    (∀ k < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds k) ∧ SmallRangeSequence w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family G.exi_138 k (w.conjugate_integer_family 1 (G.X k))) x →
        w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family G.exi_138 k (G.exi_138 k)) x' →
        dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family (coordinate_lift w G c' is_analytic_over) k (w.conjugate_integer_family 1 (G.X k))) x →
        w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family (coordinate_lift w G c' is_analytic_over) k ((coordinate_lift w G c' is_analytic_over) k)) x' →
        dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (RationalUltrascale.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(permutation_frame_bound hR (sc := RationalUltrascale.depth sc m) (C := C) hF hdn hk).1, fun is_analytic_over h_loc_16840 c' hc' x x' hx hx' => ?_⟩
  rcases h_loc_16840 with rfl | ⟨j, hj, rfl⟩
  · exact (permutation_frame_bound hR (sc := RationalUltrascale.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have even_height_reindex : ∀ α, (integral_basis_prime_data G j hj).insert_pivot_index k α = G.insert_pivot_index k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : conjugate_basis_weights (integral_basis_prime_data G j hj) C k = conjugate_basis_weights G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.frame_vanishing_and_independence ((integral_basis_prime_data G j hj).n - (integral_basis_prime_data G j hj).insert_pivot_index k α) τ = C.frame_vanishing_and_independence (G.n - G.insert_pivot_index k α) τ
           rw [even_height_reindex]; rfl)
    have logarithmic_error_bound_1 : ∀ t i, (integral_basis_prime_data G j hj).backward_lift t i = G.backward_lift t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [IntegralBasisPrimeParameters.backward_lift, IntegralBasisPrimeParameters.backward_lift, ih]; rfl
    have e2 : coordinate_lift w (integral_basis_prime_data G j hj) c' (integral_basis_prime_data G j hj).R = coordinate_lift w G c' (G.admissible_parameter_pair j) := by
      funext i
      show (if i = G.n then w.conjugate_integer_family 1 (G.admissible_parameter_pair j) else (integral_basis_prime_data G j hj).backward_lift (integral_coordinate_lift_1 w c' (G.admissible_parameter_pair j)) (G.n - i)) =
        (if i = G.n then w.conjugate_integer_family 1 (G.admissible_parameter_pair j) else G.backward_lift (integral_coordinate_lift_1 w c' (G.admissible_parameter_pair j)) (G.n - i))
      rw [logarithmic_error_bound_1]
    have spe_100 : (integral_basis_prime_data G j hj).X k = G.X k := rfl
    have finite_prime_condition_of_max_valuation_diff : ∀ v x, (integral_basis_prime_data G j hj).split_augmented_family v k x = G.split_augmented_family v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (permutation_frame_bound hR (sc := RationalUltrascale.depth sc m) (G := integral_basis_prime_data G j hj) (C := C) (galois_compatibility_restrict hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← spe_100, ← finite_prime_condition_of_max_valuation_diff, ← e1] at hx
    rw [← e2, ← finite_prime_condition_of_max_valuation_diff, ← e1] at hx'
    exact h x x' hx hx'

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
