module

public import P.WeightFiltrationZero_M91226
public import P.ExistsScaledComparisonMaps_M75583
public import P.UniformizationCoord_M01095
public import P.DistLeOfApproxMinimizers_M43750
public import P.FiniteUnionLeSum_M19182
public import P.UniformBasisCoordinates_M00621
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisAutomorphisms
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_sum_congr {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s v := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem projection_sum_character_eq_zero {w : FlatUltrafilterModel L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0
      rw [← MetricCone.nnreal_zero_smul (0 : w.W.M.F), Mri_100.residue_weight_eq_succ]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [Mri_100.filtration_sum_projection, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem sum_character_fin_eq_range {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : Set X} (hK : AdditivePairingCone K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => u i) = prime_power_fiber_scaling_finset_sum (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have wed_100 : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => u i) = prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin n => v (Fin.val i) :=
    finset_sum_congr fun i _ => by simp only [v, if_pos i.2]
  have h2 := com_125.metric_cone_finite_family_bound hK v wed_100 (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact finset_sum_congr fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisAutomorphisms

namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction ExtendedRiemannHypothesis_1.GaloisAction.GaloisAutomorphisms

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_ball_family_bound (c : ℕ) (w : FlatUltrafilterModel L) (cp : LocallyPermutationInducedMap w.toExt) (p₀ : PadicComplexValuation L)
    (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (m : ℕ)
    (C : GaloisBallFamily g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) :
    1 ≤ m → m ≤ sc.n → GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum → (∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r)) →
    (∀ k < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds k) ∧ SmallRangeSequence w sc m (G.M k)) → 0 < G.n →
    ∀ is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j) →
    ∀ γ γ₀ : residue_coordinate_space, (∀ k < G.n, prime_power_lift_condition_reindex γ (G.X k) = w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 is_analytic_over o) →
    (∀ k < G.n, thi_100 (fun o => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 is_analytic_over o)) o ≠
      G.small (w.conjugate_integer_family 1 is_analytic_over) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j =>
          ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X j)))))
        (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (integral_coordinate_lift_1 w 1 is_analytic_over)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos is_analytic_over h_loc_16840 γ γ₀ hγ h_loc_18427
  have h_le_4924 : ∀ k : Fin G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have valuation_test_element : ∀ k : Fin G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds k) := fun k => (hA k k.2).1
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_domain
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (RationalUltrascale.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have form_nonneg_of_mem : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have h_loc_10274 : siegel_uniformization_1 fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.eventually_norm_sub_fderiv_le_second_variable.comp (prime_condition_of_surjective (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have dedekind_valuation : siegel_uniformization_1 fun o (k : Fin G.n) => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X k)) o := (h_loc_10274.prime_power_lift_condition_reindex γ).prime_power_lift_condition_reindex γ₀
  have double_le_scaled_pow : siegel_uniformization_1 fun o (k : Fin G.n) => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) k o) :=
    uniform_admissible_shift w G is_analytic_over h_loc_16840 1
  obtain ⟨hu1, hI1⟩ := (joint_iff_marginals_and_independence (E := fun k : Fin G.n => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X k)))).1 dedekind_valuation
  obtain ⟨hu2, hI2⟩ := (joint_iff_marginals_and_independence
    (E := fun (k : Fin G.n) o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) k o))).1 double_le_scaled_pow
  have trdeg_of_surjective_eval_with_relation := ℛ.parameter_estimate m (fun k : Fin G.n => C.frame_vanishing_and_independence (G.n - k)) (fun k => G.MonotoneOrbitBounds k)
    (fun k => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X k))) (fun _ => 1) hcard h_le_4924 valuation_test_element hu1 (fun _ => le_rfl)
  have trdeg_quotient_ker_of_independent_vars := ℛ.parameter_estimate m (fun k : Fin G.n => C.frame_vanishing_and_independence (G.n - k)) (fun k => G.MonotoneOrbitBounds k)
    (fun (k : Fin G.n) o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) k o)) (fun _ => 1) hcard h_le_4924 valuation_test_element hu2
    (fun _ => le_rfl)
  have hω : w.GeneratedFunctionAlgebra sc.ω := hF.log_terms_le_fractional_powers.2.2.1.2.1
  have extension_size_le : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have hc : w.extension_set_of_finset ≤ sc.T := by
    have hlo_156 : w.extension_set_of_finset ^ 10 ≤ sc.T := hF.log_terms_le_fractional_powers.2.2.2
    have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ extension_size_le (by norm_num)
    linarith
  have htop : integral_coordinate_lift_1 w 1 is_analytic_over = w.conjugate_integer_family 1 is_analytic_over := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_le_4700 : ∀ α : Fin G.n, thi_100 (fun o => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X α))) o ≠
      w.conjugate_integer_family 1 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds α) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) α o)) o) ≤ (RationalUltrascale.depth sc m).τ / 2 := by
    intro α
    have hiv : w.conjugate_integer_family 1 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds α) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) α o)) =
        G.small (w.conjugate_integer_family 1 is_analytic_over) α := by
      funext o
      show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds α) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) α o)) = _
      rw [htop, IntegralBasisPrimeParameters.NumberFieldResidues_1.top_residue_val G _ α.2 o, basis_coordinates_mod_lift_1 (w.is_transcendence_basis_sum_elim 1)]
    show thi_100 (fun o => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X α))) o ≠
      w.conjugate_integer_family 1 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds α) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (h_loc_18427 α α.2).trans ?_
    have h_loc_1979 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.residue_condition
    rw [div_le_iff₀ hu]
    have form_nonneg_of_mem : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg form_nonneg_of_mem (le_trans zero_le_one exists_normalized_moment_derivative)]
  have exists_uniform_witt_lifts : ∀ P ∈ (RationalUltrascale.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n ((RationalUltrascale.depth sc m).τ / 4) E fun α => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X α))) := by
    intro P hP
    have h_loc_14536 : P ∈ w.GermExpressionBound := hω hP
    have hQR : (0 : ℝ) < (G.is_conjugate_at_level : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.is_conjugate_at_level)
    have h_loc_12156 : (G.is_conjugate_at_level : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.scaled_prime_power_le
      have h4 : (1 : ℝ) ≤ w.extension_set_of_finset ^ 4 * G.prime_weight_2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ extension_size_le) G.one_le_value
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.is_conjugate_at_level : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.exists_uniform_witt_lifts P hP
    have h_mem_1963 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n / (G.is_conjugate_at_level : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n / (G.is_conjugate_at_level : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n / (G.is_conjugate_at_level : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n / (G.is_conjugate_at_level : ℝ) := by positivity
      have form_nonneg_of_mem : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (RationalUltrascale.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have h_loc_24806 : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ (G.is_conjugate_at_level : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n ≤ sc.τ / 32 * G.is_conjugate_at_level :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
          have h_loc_6344 : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.hundred_le_thirtieth_power]
            linarith [sc.hundred_le_thirtieth_power]
          exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le hT.le) h_loc_6344)
        nlinarith
      exact_mod_cast this.trans h_loc_12156
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.MonotoneOrbitBounds α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate h_loc_14536 (RationalUltrascale.depth sc m).n (q := fun α : Fin G.n => G.MonotoneOrbitBounds α) G.B₀ h_loc_24806 hBN
      (fun α => prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X α))) dedekind_valuation
    have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (RationalUltrascale.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le h_loc_12156
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (RationalUltrascale.depth sc m).n / (G.is_conjugate_at_level : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR h_loc_12156
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.tau_pos]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans hlo_101⟩
  have hdist := com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers w trdeg_of_surjective_eval_with_relation trdeg_quotient_ker_of_independent_vars hω hc h_le_4700 exists_uniform_witt_lifts
  ·
    haveI : w.W.IsDense := w.toMaskedCoefficientBounds.toExt.is_dense_of_hypotheses
    obtain ⟨K1, hK1, h_mem_1612, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - k)) (G.MonotoneOrbitBounds k) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X k))))
      fun k => ⟨ℛ.preserved_under_nonneg_shift _ (h_le_4924 k) (valuation_test_element k) (hu1 k), ℛ.fix _ (h_le_4924 k) (valuation_test_element k) (hu1 k)⟩
    obtain ⟨K2, hK2, h_mem_378, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - k)) (G.MonotoneOrbitBounds k)
        fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) k o))
      fun k => ⟨ℛ.preserved_under_nonneg_shift _ (h_le_4924 k) (valuation_test_element k) (hu2 k), ℛ.fix _ (h_le_4924 k) (valuation_test_element k) (hu2 k)⟩
    have hb1 : (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - k)) (G.MonotoneOrbitBounds k) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X k)))) =
        prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j => ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X j))) := by
      rw [finset_sum_congr fun k _ => one_smul ℝ≥0 _]
      exact sum_character_fin_eq_range hK1 G.n
        (fun j => ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X j)))) fun j hj => h_mem_1612 ⟨j, hj⟩
    have hb2 : (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - k)) (G.MonotoneOrbitBounds k)
          fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) k o)) =
        equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (integral_coordinate_lift_1 w 1 is_analytic_over)) 0 := by
      rw [finset_sum_congr fun k _ => one_smul ℝ≥0 _, weight_filtration_zero]
      exact sum_character_fin_eq_range hK2 G.n
        (fun j => ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds j) (G.small (integral_coordinate_lift_1 w 1 is_analytic_over) j o))
        fun j hj => h_mem_378 ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have h_loc_25039 : (prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j =>
        ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X j)))).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      projection_sum_character_eq_zero _ _ fun j hj => (ℛ.preserved_under_nonneg_shift _ (h_le_4924 ⟨j, Finset.mem_range.1 hj⟩) (valuation_test_element ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).mul_volume_ball_le_lintegral_of_circle_average
    have h_loc_1083 : (equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (integral_coordinate_lift_1 w 1 is_analytic_over)) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      rw [weight_filtration_zero]
      exact projection_sum_character_eq_zero _ _ fun j hj => (ℛ.preserved_under_nonneg_shift _ (h_le_4924 ⟨j, Finset.mem_range.1 hj⟩)
        (valuation_test_element ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).mul_volume_ball_le_lintegral_of_circle_average
    have h_mem_2130 : ∀ y : w.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → y.exists_maximal_ideal_of_valuation = y := fun y hy => by
      unfold Mri_100.exists_maximal_ideal_of_valuation
      rw [hy, neg_zero, Mri_100.scalar_action_zero]
    have eval2_smul_of_is_homogeneous : ∀ y : w.W.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → (g.β.toNNReal • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun y hy => by
      rw [Mri_100.residue_weight_eq_succ, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_condition.le
    have h1 := (S.exists_alg_closed_valuation_extension.filtration_projection_properties (g.β.toNNReal • prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j =>
        ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X j))))
      (g.β.toNNReal • equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (integral_coordinate_lift_1 w 1 is_analytic_over)) 0)).1
    rw [h_mem_2130 _ (eval2_smul_of_is_homogeneous _ h_loc_25039), h_mem_2130 _ (eval2_smul_of_is_homogeneous _ h_loc_1083), MetricCone.dist_smul_smul, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.beta_condition.le)

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
