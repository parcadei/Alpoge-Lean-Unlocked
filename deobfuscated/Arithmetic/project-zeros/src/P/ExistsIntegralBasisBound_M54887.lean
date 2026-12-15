module
public import P.FrameVanishingAndIndependence_M56023
public import P.EquivariantResidueCondition_M42600
public import P.WeightFiltrationZero_M91226
public import P.PermutationFrameBound_M41008
public import P.BackwardLiftEqRecursive_M31150
public import P.ProjectionSumCharacterEqZero_M55217
public import P.BasisLiftModulusCongr_M21049
public import P.PairingActionInvariant_M21962
public import P.SumSqNormInnerMatrixMulVecEq_M43688

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_integral_basis_bound (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (cp : LocallyPermutationInducedMap w.toExt) (p₀ : PadicComplexValuation L)
    (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (m : ℕ)
    (C : GaloisBallFamily g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B),
    1 ≤ m → m ≤ sc.n → equivariant_residue_condition_2 c₀ w S → GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum →
    (∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r)) →
    (∀ k < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds k) ∧ SmallRangeSequence w sc m (G.M k)) →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • galois_weight_sum_1 ℛ G C.frame_vanishing_and_independence)) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • galois_weight_series ℛ G C.frame_vanishing_and_independence)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := GaloisMeasures.galois_extension_family_estimate (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (GaloisMeasures.galois_ball_extension c w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA k hk).1

theorem exists_galois_basis_bound (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (cp : LocallyPermutationInducedMap w.toExt) (p₀ : PadicComplexValuation L)
    (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p₀) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (m : ℕ)
    (C : GaloisBallFamily g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B),
    1 ≤ m → m ≤ sc.n → equivariant_residue_condition_2 c₀ w S → GaloisPrimeCompatibility w G c (RationalUltrascale.depth sc m) g p₀ scaled_pair_sum →
    (∀ r ≤ G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence r)) →
    (∀ k < G.n, SmallRangeSequence w sc m (G.MonotoneOrbitBounds k) ∧ SmallRangeSequence w sc m (G.M k)) →
    ∀ is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j) →
    ∀ γ : residue_coordinate_space, (∀ k < G.n, prime_power_lift_condition_reindex γ (G.X k) = w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 is_analytic_over o) →
      dist (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (γ • galois_weight_series ℛ G C.frame_vanishing_and_independence))) (S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • galois_weight_series ℛ G C.frame_vanishing_and_independence)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := GaloisMeasures.galois_extension_family_estimate (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA is_analytic_over h_loc_16840 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with form_nonneg_of_mem | hnpos
  · have h0 : galois_weight_series ℛ G C.frame_vanishing_and_independence = 0 := by simp [galois_weight_series, form_nonneg_of_mem, prime_power_fiber_scaling_finset_sum]
    rw [h0, pri_109]
    simp [form_nonneg_of_mem]
  have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s u' := by
    intro s u u' h
    unfold prime_power_fiber_scaling_finset_sum
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, h_arg_1800, h_arg_3217⟩ := GaloisMeasures.exists_common_residue_coordinates w G is_analytic_over h_loc_16840
  let ν : w.W.M.F → S.X := fun y => S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • y)
  have h_loc_17816 : ∀ (h : residue_coordinate_space) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • h • y) = h • S.exists_fixed_tripotent_of_idempotent (g.β.toNNReal • y)
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.permutation_smul]
    exact ExtendedRiemannHypothesis_1.EquivariantResidueModel.equivariant_permutation S h (g.β.toNNReal • y)
  let x₀ := galois_weight_series ℛ G C.frame_vanishing_and_independence
  let S₀ := GaloisMeasures.equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (GaloisMeasures.integral_coordinate_lift_1 w 0 is_analytic_over)) 0
  let S₁ := GaloisMeasures.equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (GaloisMeasures.integral_coordinate_lift_1 w 1 is_analytic_over)) 0
  let P₁ := prime_power_fiber_scaling_finset_sum (Finset.range G.n) fun j => ℛ.pow_100 (C.frame_vanishing_and_independence (G.n - j)) (G.MonotoneOrbitBounds j) (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (G.X j)))
  have h_ne_zero_8 : G.small (GaloisMeasures.integral_coordinate_lift_1 w 0 is_analytic_over) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [GaloisMeasures.integral_coordinate_lift_1]
  have h_loc_14658 : ∀ j < G.n, SublatticeShiftAndTailConditions w sc nat_matrix_to_real B m (C.frame_vanishing_and_independence (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have h_loc_5334 : γ₀ • x₀ = S₀ := by
    show γ₀ • prime_power_fiber_scaling_finset_sum _ _ = GaloisMeasures.equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (GaloisMeasures.integral_coordinate_lift_1 w 0 is_analytic_over)) 0
    rw [smul_finset_sum_character_1, GaloisMeasures.weight_filtration_zero]
    refine eval_eq_zero_of_aeval_eq_zero_of_indep fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (h_loc_14658 j hj') (hA j hj').1 γ₀ (G.X j) (G.siegel_uniformization_coordinate_2 hj'), h_arg_1800 j hj', h_ne_zero_8]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • prime_power_fiber_scaling_finset_sum _ _ = _
    rw [smul_finset_sum_character_1, smul_finset_sum_character_1]
    refine eval_eq_zero_of_aeval_eq_zero_of_indep fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.siegel_uniformization_coordinate_2 hj'
    rw [ℛ.eqv (h_loc_14658 j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (h_loc_14658 j hj') (hA j hj').1 γ₀ _ (hu.prime_power_lift_condition_reindex γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_loc_5334, h_loc_17816 γ₀ (γ • x₀), h_loc_17816 γ₀ x₀]
    exact ((S.exists_universal_polynomial_system.isometry_action γ₀).dist_eq _ _).symm
  have h_loc_18716 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (GaloisMeasures.equivariant_weight_filtration ℛ G C.frame_vanishing_and_independence G.MonotoneOrbitBounds (G.small (GaloisMeasures.integral_coordinate_lift_1 w c' is_analytic_over)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (GaloisMeasures.galois_ball_extension c w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hF hT hA).2 is_analytic_over h_loc_16840 c' hc'
      fun k hk => (hc w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA k hk).2 is_analytic_over h_loc_16840 c' hc'
  have h_loc_6260 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    GaloisMeasures.galois_ball_family_bound c w cp p₀ S sc g scaled_pair_sum G m C nat_matrix_to_real B ℛ hm1 hmn hF hT hA hnpos is_analytic_over h_loc_16840 γ γ₀ hγ h_arg_3217
  have h1 := h_loc_18716 1 (Or.inr rfl)
  have h0 := h_loc_18716 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.ramification_index_pos.le
  have h_lt_186 : 0 ≤ g.β := g.beta_condition.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add h_loc_6260 h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_lt_186]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end ExtendedRiemannHypothesis_1.GaloisAction
