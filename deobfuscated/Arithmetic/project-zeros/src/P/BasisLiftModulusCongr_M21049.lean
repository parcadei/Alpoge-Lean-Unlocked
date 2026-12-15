module

public import P.WeightFiltrationZero_M91226
public import P.ExistsFinEnumeration_M09338
public import P.GaloisWeightReindex_M00668
public import P.ExistsScaledComparisonMaps_M75583

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem frame_vanishing_at_zero {g : FiniteSetWithZeroAndFinset} {n R : ℕ} {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : GaloisBallFamily g n R scaled_pair_sum ϑ) :
    C.frame_vanishing_and_independence 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).concatenate_intervals k μ = 0
  unfold ValuativeRankOneBounds.concatenate_intervals
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.eq_zero_of_ne_nonzero τ i, if_neg (by omega)]

theorem power_basis_coordinates {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {nat_matrix_to_real : ℕ} {B : ℝ} (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (a : galois_weight_type L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : characteristic_locus → 𝓞 L) :
    ℛ.pow_100 a q (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (y o)) = ℛ.pow_100 a q' (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q' (y o)) := by
  subst hq
  rfl

theorem basis_lift_modulus_congr {w : FlatUltrafilterModel L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q t) = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q' t) := by
  subst hq
  rfl

theorem uniform_basis_coordinates_1 {w : FlatUltrafilterModel L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : characteristic_locus → 𝓞 L)
    (hu : siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q' (y o)) : siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (y o) := by
  subst hq
  exact hu

theorem small_orbit_retraction {w : FlatUltrafilterModel L} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (top : characteristic_locus → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [IntegralBasisPrimeParameters.small, hd, IntegralBasisPrimeParameters.backward_lift]
  rw [basis_lift_modulus_congr (w := w) (show G.MonotoneOrbitBounds k = G.MonotoneOrbitBounds (G.n - (d + 1)) by rw [hk']), basis_coordinates_mod_lift_1]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {nat_matrix_to_real : ℕ} {B : ℝ}

theorem equivariant_weight_filtration_congr (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (a : ℕ → galois_weight_type L) (coordinate_lift_mul_vec : ℕ → ℕ)
    [∀ j, NeZero (coordinate_lift_mul_vec j)] {v v' : ℕ → characteristic_locus → 𝓞 L} (wed_100 : ∀ j < G.n, v j = v' j) (h : ℕ) :
    equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v h = equivariant_weight_filtration ℛ G a coordinate_lift_mul_vec v' h := by
  unfold equivariant_weight_filtration prime_power_fiber_scaling_finset_sum
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [wed_100 j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem galois_ball_scale_bound (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) {c : ℕ} {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L}
    {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : GaloisBallFamily g m G.n scaled_pair_sum ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum) (hT : ∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r))
    (coordinate_lift_mul_vec : ℕ → ℕ) [∀ j, NeZero (coordinate_lift_mul_vec j)] (v : ℕ → characteristic_locus → 𝓞 L)
    (hA : ∀ j < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds j) ∧ SmallRangeSequence w sc m (coordinate_lift_mul_vec j))
    (hU : ∀ j < G.n, siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o))
    (hiv : ∀ j < G.n, (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family v k (G.indexed_integral_value v h k))
      (equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence coordinate_lift_mul_vec v h) := by
  obtain ⟨σ, hσ⟩ := FiniteMetricSets.exists_fin_enumeration (Finset.range G.n)
  have h_loc_5199 : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (FiniteMetricSets.enumeration_mem hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.MonotoneOrbitBounds (σ i) else coordinate_lift_mul_vec (σ i)
  haveI tan_101 : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i) := fun i o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (q i) (G.indexed_integral_value v h (σ i) o)
  have h_loc_8305 : ∀ i, (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X i o)) = G.indexed_integral_value v h (σ i) := by
    intro i
    funext o
    show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (q i) (G.indexed_integral_value v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [basis_lift_modulus_congr (show q i = G.MonotoneOrbitBounds (σ i) from if_pos hi)]
      simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_pos hi, basis_coordinates_mod_lift_1]
    · rw [basis_lift_modulus_congr (show q i = coordinate_lift_mul_vec (σ i) from if_neg hi)]
      simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_neg hi]
      exact congrFun (hiv _ (h_loc_5199 i)) o
  have hunif : ∀ i, siegel_uniformization_1 (X i) := by
    intro i
    show siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (q i) (G.indexed_integral_value v h (σ i) o)
    by_cases hi : σ i < h
    · refine uniform_basis_coordinates_1 (show q i = G.MonotoneOrbitBounds (σ i) from if_pos hi) _ ?_
      have e : (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds (σ i)) (G.indexed_integral_value v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_pos hi, basis_coordinates_mod_lift_1]
      rw [e]
      exact G.siegel_uniformization_coordinate_2 (h_loc_5199 i)
    · refine uniform_basis_coordinates_1 (show q i = coordinate_lift_mul_vec (σ i) from if_neg hi) _ ?_
      simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_neg hi]
      exact hU _ (h_loc_5199 i)
  have hadm : ∀ i, SmallRangeSequence w sc m (q i) := fun i => by
    show SmallRangeSequence w sc m (ite _ _ _)
    split
    · exact (hA _ (h_loc_5199 i)).1
    · exact (hA _ (h_loc_5199 i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.is_transcendence_basis_sum_elim 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have form_nonneg_of_mem : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.parameter_estimate m (fun i => C.frame_vanishing_and_independence (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => (1 : ℝ≥0) • ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - σ i)) (q i) (X i)) =
      equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence coordinate_lift_mul_vec v h := by
    show _ = prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j => if j < h then ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (G.X j)
      else ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (coordinate_lift_mul_vec j) fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o)
    rw [FiniteMetricSets.sum_character_reindex_fin hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - σ i)) (q i) (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (q i) (G.indexed_integral_value v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, power_basis_coordinates ℛ _ (show q i = G.MonotoneOrbitBounds (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_pos hi, basis_coordinates_mod_lift_1]
    · rw [if_neg hi, power_basis_coordinates ℛ _ (show q i = coordinate_lift_mul_vec (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_neg hi]
  rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]
  refine NumberFieldGalois_6.finite_galois_weight_reindex (fun i => G.sum_sq_norm_inner_matrix_mul_vec_eq k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact FiniteMetricSets.enumeration_injective hσ (G.factorial_exp_bound_inj hk (h_loc_5199 i).le (h_loc_5199 j).le hij)
  · intro i τ
    show C.frame_vanishing_and_independence (G.n - G.insert_pivot_index k (G.sum_sq_norm_inner_matrix_mul_vec_eq k hk (σ i))) τ = (1 : ℝ≥0) • C.frame_vanishing_and_independence (G.n - σ i) τ
    rw [G.insert_pivot_index_inverse hk (h_loc_5199 i).le, one_smul]
  · intro α hα τ
    show C.frame_vanishing_and_independence (G.n - G.insert_pivot_index k α) τ = 0
    by_cases hlt : G.insert_pivot_index k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := FiniteMetricSets.enumeration_surjective_on hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.delete_insert_pivot hk α hlt])
    · rw [show G.n - G.insert_pivot_index k α = 0 by omega, frame_vanishing_at_zero]
      rfl
  · intro p
    rw [RationalUltrascale.depth_index hm1 hmn]
    exact (C.S _ _).concatenate_intervals_bound_1 fun i => C.valuation_eval_le_one _ _ i
  · intro i
    rw [G.indexed_value_restrict v hk h1 h2 (h_loc_5199 i).le]
    exact (h_loc_8305 i).symm

theorem galois_ball_residue_model (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) {c : ℕ} {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L}
    {cp : LocallyPermutationInducedMap w.toExt} (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : GaloisBallFamily g m G.n scaled_pair_sum ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum)
    (hT : ∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r)) (coordinate_lift_mul_vec : ℕ → ℕ) [∀ j, NeZero (coordinate_lift_mul_vec j)] (v : ℕ → characteristic_locus → 𝓞 L)
    (hA : ∀ j < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds j) ∧ SmallRangeSequence w sc m (coordinate_lift_mul_vec j))
    (hU : ∀ j < G.n, siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o))
    (hiv : ∀ j < G.n, (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o))) = v j)
    (h_arg_3960 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family v k (w.conjugate_integer_family 1 (G.X k))) x →
      w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family v k (v k)) x' →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence coordinate_lift_mul_vec v 0)) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence coordinate_lift_mul_vec v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine equivariant_residue_model_lift S g.β.toNNReal ℛ G C.frame_vanishing_and_independence coordinate_lift_mul_vec v (g.β / sc.T) fun k hk => ?_
  have hx := galois_ball_scale_bound ℛ G C hm1 hmn hF hT coordinate_lift_mul_vec v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := galois_ball_scale_bound ℛ G C hm1 hmn hF hT coordinate_lift_mul_vec v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.indexed_integral_value v (k + 1) k = w.conjugate_integer_family 1 (G.X k) := by
    simp only [IntegralBasisPrimeParameters.indexed_integral_value, if_pos (Nat.lt_succ_self k)]
  have e2 : G.indexed_integral_value v k k = v k := by simp only [IntegralBasisPrimeParameters.indexed_integral_value, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact h_arg_3960 k hk _ _ hx hx'

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures

namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_ball_extension (c : ℕ) (w : FlatUltrafilterModel L) (cp : LocallyPermutationInducedMap w.toExt) (p₀ : PadicComplexValuation L)
    (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (m : ℕ)
    (C : GaloisBallFamily g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B) :
    1 ≤ m → m ≤ sc.n → GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum → (∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r)) →
    (∀ k < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds k) ∧ SmallRangeSequence w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family G.exi_138 k (w.conjugate_integer_family 1 (G.X k))) x →
        w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family G.exi_138 k (G.exi_138 k)) x' →
        dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • galois_weight_sum_1 ℛ G C.frame_vanishing_and_independence)) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • galois_weight_series ℛ G C.frame_vanishing_and_independence)) ≤
        G.n * g.β / sc.T) ∧
    ∀ is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family (coordinate_lift w G c' is_analytic_over) k (w.conjugate_integer_family 1 (G.X k))) x →
        w.galois_approximation_condition (RationalUltrascale.depth sc m) (conjugate_basis_weights G C k) (G.split_augmented_family (coordinate_lift w G c' is_analytic_over) k ((coordinate_lift w G c' is_analytic_over) k)) x' →
        dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (integral_coordinate_lift_1 w c' is_analytic_over)) 0))
          (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • galois_weight_series ℛ G C.frame_vanishing_and_independence)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun h_arg_3960 => ?_, fun is_analytic_over h_loc_16840 c' hc' h_arg_3960 => ?_⟩
  · rw [← equivariant_weight_filtration_zero ℛ G C.frame_vanishing_and_independence, ← equivariant_terminal_eq ℛ G C.frame_vanishing_and_independence G.M G.exi_138]
    exact galois_ball_residue_model ℛ G S C hm1 hmn hF hT G.M G.exi_138 hA (fun j hj => G.uniform_basis_coordinates hj.le)
      (fun j hj => G.reconstruct_basis_coordinates_mod hj.le) h_arg_3960
  · have e : ∀ j < G.n, coordinate_lift w G c' is_analytic_over j = G.small (integral_coordinate_lift_1 w c' is_analytic_over) j := fun j hj => by
      unfold coordinate_lift
      rw [if_neg hj.ne]
    rw [equivariant_weight_filtration_congr ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (fun j hj => (e j hj).symm) 0, ← equivariant_terminal_eq ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (coordinate_lift w G c' is_analytic_over)]
    refine galois_ball_residue_model ℛ G S C hm1 hmn hF hT G.MonotoneOrbitBounds (coordinate_lift w G c' is_analytic_over) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) h_arg_3960
    · rw [e j hj]
      exact (joint_iff_marginals_and_independence.1 (GaloisAutomorphisms.uniform_admissible_shift w G is_analytic_over h_loc_16840 c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact small_orbit_retraction G (integral_coordinate_lift_1 w c' is_analytic_over) hj

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
