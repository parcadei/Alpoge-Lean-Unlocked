module

public import P.LogQuadraticBound_M82282
import P.ExistsBoundedLocalIdealExpansion_M07929
import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeDistributions_1
open MetricCone

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_characteristic_interval_le (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) (int_109 : arithmetic_coordinate_condition.BoundedDescendingFiltration r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (arithmetic_coordinate_condition.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => int_109.anti h) fun h => int_109.anti h
  have main := arithmetic_coordinate_condition.sublattice_induction_estimate hY int_109 (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem sum_character_convolution (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) (int_109 : arithmetic_coordinate_condition.BoundedDescendingFiltration r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (arithmetic_coordinate_condition.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (sum_characteristic_interval_le hY int_109 h0 hc χ h₀)
  have neg := sum_characteristic_interval_le hY int_109 h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section AdmissibleSequenceBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_steps_extend (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem sum_steps_direct_sum (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') (hc : filtration_pair_condition_1 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := scale_radius_one_iff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have h_measurable := scale_radius_one_iff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.discrete_filtration_and_step_eq_top one_pos floor.le
  obtain ⟨int_109, top'⟩ := h_measurable.discrete_filtration_and_step_eq_top one_pos floor.le
  have merge := sum_character_convolution hY int_109 (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.sum_step_eq_finset_sup one_pos h_measurable i
  simp only [floor] at conv
  simp only [arithmetic_coordinate_condition.conv, ← conv] at merge
  have wide := sum_steps_extend h φ ρ'
  have h_loc_18541 := sum_steps_extend h' φ ρ
  have h_loc_8165 := sum_steps_extend (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at h_loc_18541
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at h_loc_8165
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, h_loc_18541, h_loc_8165] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem subspace_filtration_bound (U : M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by simp), Mri_100.step_eq_bot_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Mri_100.single_step_apply, low, high]
end AdmissibleSequenceBounds

section ArithmeticHypotheses
variable {L : Type*} [CompleteValuedLattice L] {y y' w w' : Mri_100 L}

def satisfies_submodule_family (w y : Mri_100 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem satisfies_submodule_family.filtration_pair_of_submodule_family (h : satisfies_submodule_family w y) (h' : satisfies_submodule_family w' y') (hc : filtration_pair_condition_1 y y') : filtration_pair_condition_1 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem satisfies_submodule_family.represents_ultralimit_scalar_action (h : satisfies_submodule_family w y) (c : ℝ) : satisfies_submodule_family (w.represents_ultralimit_scalar_action c) y := fun a => h (a - c)

theorem scaled_filtration_compatible (y : Mri_100 L) (a : ℝ≥0) : satisfies_submodule_family (y.prime_weight_bound_of_uniform_estimate a) y := fun b => by
  rw [Mri_100.truncated_filtration_step]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem smul_satisfies_submodule_family (y : Mri_100 L) (t : ℝ≥0) : satisfies_submodule_family (t • y) y := fun b => by
  rw [Mri_100.smul_eq_left_mul_matrix, Mri_100.unitriangular_reduction_step, Mri_100.const_step]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem residual_subspace_relation {U U' : L} (h : U' ≤ U) : filtration_pair_condition_1 (Mri_100.algebraic_independent_of_adjoin_eq_top U) (Mri_100.algebraic_independent_of_adjoin_eq_top U') := fun a b => by
  rw [Mri_100.single_step_apply, Mri_100.single_step_apply]
  split_ifs <;> simp [h]
end ArithmeticHypotheses

section number_field_zeta_condition
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem derivation_of_differential_mem_span (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.log_triv_eq_degree, d.trivial_divisor_degree] using d.divisor_weight_eq_neg_sum (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) exists_map_of_commuting_action h

theorem filtration_functional_add (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (h_loc_5030 : A.type_a_weight_parity_condition y') (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') (hc : filtration_pair_condition_1 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [derivation_of_differential_mem_span d (exists_map_of_commuting_action.box h_loc_5030) (h.box h'), derivation_of_differential_mem_span d exists_map_of_commuting_action h, derivation_of_differential_mem_span d h_loc_5030 h', sum_steps_direct_sum h h' hc, neg_add]

theorem leading_add (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') (hc : filtration_pair_condition_1 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.leading_derivative_estimate (y ⊞₂ y') z (ρ + ρ') r t = d.leading_derivative_estimate y z ρ r t + d.leading_derivative_estimate y' z ρ' r t :=
  sum_steps_direct_sum h h' hc fun U =>
    d.finite_support_mul_log_norm (DenseRationalPlaceSystem.odd_block_subobject z r) (rational_row_matrix t r) U - Fin_101.eta_100 U * (z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(t : ℝ)|)

theorem discrepancy_of_residual_filtrations (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.homogeneous_gradient_estimate ℓ (Mri_100.algebraic_independent_of_adjoin_eq_top U) (Mri_100.algebraic_independent_of_adjoin_eq_top U') = A.prime_local_discrepancy ℓ U U' := by
  have m := scale_radius_one_iff.2 (subspace_filtration_bound U)
  have m' := scale_radius_one_iff.2 (subspace_filtration_bound U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have h_loc_2226 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [DenseRationalPlaceSystem.step_average_lattice_relation ℓ one_pos m m']
  simp only [m.sum_step_eq_finset_sup one_pos m', div_one, Nat.floor_natCast, levels, h_loc_2226]
  norm_num [Mri_100.single_step_apply, DenseRationalPlaceSystem.local_image_bot, DenseRationalPlaceSystem.prime_local_discrepancy]
  rw [(A.pl ℓ).T.ree_100 le_sup_left, (A.pl ℓ).T.ree_100 (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.ree_100 le_rfl, sup_comm U', sup_comm (A.disjoint_average_norm_dist_bounds ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem degree_defect_smul {U U' : A.M.Sub Unit} (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (t : ℝ≥0) (c c' : ℝ) :
    d.profile_distance ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U') := by
  have box : (t • Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c ⊞₂ (t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c' =
      (t • (Mri_100.algebraic_independent_of_adjoin_eq_top (U ⊔ U') ⊞₂ Mri_100.algebraic_independent_of_adjoin_eq_top (U ⊓ U'))).represents_ultralimit_scalar_action (c' + c) := by
    rw [Mri_100.scalar_action_add_left, binary_sum_comm, Mri_100.scalar_action_add_left, binary_sum_comm, Mri_100.shift_shift_1, ← smul_metric_cone_box, Mri_100.residual_rank_join_meet_identity]
  have chain := filtration_functional_add d (DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top (h.sup h')) (DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top (h.inf h')) (subspace_filtration_bound _) (subspace_filtration_bound _)
    (residual_subspace_relation inf_le_sup)
  simp only [SubspaceDegree.profile_distance, box, d.density_shift_smul, chain, d.residual_rank_eq_neg, DenseRationalPlaceSystem.gradient_shift_invariant, DenseRationalPlaceSystem.gradient_smul, discrepancy_of_residual_filtrations,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem exists_supported_approximation (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (a : ℝ≥0) : ∃ w, A.type_a_weight_parity_condition w ∧ d.D w ≤ d.D y ∧
    dist w (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 2 ∧ weighted_atlas_transform.is_bounded_integral_filtration w (2 * ⌈(a : ℝ)⌉₊) ∧ satisfies_submodule_family w y := by
  have hm := RealScaleEstimates.pairing_singleton_eq_integral A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.prime_weight_bound_of_uniform_estimate n).mul_volume_ball_le_lintegral_of_circle_average
  have mean : |m| ≤ n := RealScaleEstimates.abs_action_le_of_bounded_filtration hm (Mri_100.bounded_filtration_truncate y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ), (exists_map_of_commuting_action.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action _, (RealScaleEstimates.height_scalar_action d _ _).trans_le (d.level_bound_antitone exists_map_of_commuting_action n),
    ?_, ((RealScaleEstimates.truncation_bounded hy n).represents_ultralimit_scalar_action _).mono (by omega), (scaled_filtration_compatible y n).represents_ultralimit_scalar_action _⟩
  have shift : dist ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation ≤ 1 := by
    have e : (y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ) = (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation.represents_ultralimit_scalar_action (⌈-m⌉ + m) := by
      rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_shift_1]
      congr 1
      ring
    rw [e, Mri_100.dist_scalar_action hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 1 := by
    refine (Mri_100.dist_normalize_le_of_zero hm _ _).trans ((RealScaleEstimates.dist_prime_weights_le_abs_sub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation]
end number_field_zeta_condition

end Ari_102.number_field_zeta_condition.PrimeDistributions_1
