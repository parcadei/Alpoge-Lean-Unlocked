import P.ArithmeticFunctionFamily_M32806
import P.ExistsResidueSpecialization_M40362
import P.FinrankAdjoinLeCardOfGaloisLabels_M86264

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.AlgebraicSubextensions
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem exists_scale_with_power_bound {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem definable_weighted_column_data (f : extension_valuation_condition k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := GeneratedSubfields.exists_finite_transcendence_basis f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem general_position_mul (n : U ≠ ⊥) (g : ideal_set_condition k (U' : Set K)) : ideal_set_condition k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, map_tensor_action_1, b, combine_algebra_blocks, e⟩ => ⟨_, Submodule.mul_mem_mul m map_tensor_action_1, _, Submodule.mul_mem_mul m combine_algebra_blocks, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem ideal_set_condition_pow (n : U ≠ ⊥) (g : ideal_set_condition k (U : Set K)) {j : ℕ} (h : 0 < j) : ideal_set_condition k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact general_position_mul (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem mem_filtered_section_of_step {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : valuation_bound_of_derivation_stability τ u c ∈ FilteredRationalSection τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem constant_mem_filtered_section {S : Set K} {u : K} (h : u ∈ S) : C u ∈ FilteredRationalSection τ S := by
  simpa [valuation_bound_of_derivation_stability] using mem_filtered_section_of_step (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem mul_mem_filtered_rational_section {s s' : MvPowerSeries σ K} (h : s ∈ FilteredRationalSection τ (U : Set K)) (h' : s' ∈ FilteredRationalSection τ (U' : Set K)) : s * s' ∈ FilteredRationalSection τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : valuation_bound_of_derivation_stability τ u c * valuation_bound_of_derivation_stability τ u' c' = valuation_bound_of_derivation_stability τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [valuation_bound_of_derivation_stability, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact mem_filtered_section_of_step (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem pow_succ_mem_filtered_section {s : MvPowerSeries σ K} (h : s ∈ FilteredRationalSection τ (U : Set K)) (i : ℕ) : s ^ i ∈ FilteredRationalSection τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact constant_mem_filtered_section (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact mul_mem_filtered_rational_section ih h
theorem degree_le_mul_of_power_membership [LinearOrder σ] {T j : ℕ} (h : subspace_bound_condition τ U T) (eventually_eq_of_equal_invariants : 0 < j) : ∀ γ ∈ leading_exponents τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j eventually_eq_of_equal_invariants s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem exists_annihilator_degree_le (j : ℕ) : exi_111 F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [exi_111, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def mem_level_three_of_related (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (exists_uniform_section_bound : intermediate_ideal_condition_1) (even_theta_relation_estimate : ExtendedRiemannHypothesis_1) (exists_algebraic_theta_stabilizer : bounded_signed_level_realization) (cn : intermediate_field_ideal_condition) [CharZero k] (f : extension_valuation_condition k K) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : DifferentialTaylorMap t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : ideal_set_condition k (U : Set K)) (a0 : 0 < a) (is : submodule_power_condition τ U a) (cp : subspace_bound_condition τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * mem_level_three_of_related n₀) * N := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := exists_algebraic_theta_stabilizer k F K f exists_iterate_stable_prime_subset _ t D τ U ty fg a is
  have phi_apply_ne_zero : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have h_loc_1275 : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((exists_uniform_section_bound F K _ n₀ h_loc_1275 hd).2 phi_apply_ne_zero).and_eventually ((cn k F K f exists_iterate_stable_prime_subset _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (ideal_set_condition_pow ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (mem_level_three_of_related n₀)))).exists
  have eventually_eq_of_equal_invariants : 0 < j := (Nat.zero_le _).trans_lt h₃
  have norm_sq_mul_pow_le_sum_of_squares := degree_le_mul_of_power_membership cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at norm_sq_mul_pow_le_sum_of_squares
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset norm_sq_mul_pow_le_sum_of_squares)).trans (Nat.mul_le_mul_left _ ((exists_annihilator_degree_le _).le.trans h₁))
  have tendsto_inv_pow_at_top_zero : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (h_loc_1275.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j phi_apply_ne_zero (Submodule.finrank_eq_zero.1 z)
  rw [exists_annihilator_degree_le, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ tendsto_inv_pow_at_top_zero)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have exists_preimage_of_mem_degree_zero : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := exists_scale_with_power_bound (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := mem_level_three_of_related n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos exists_preimage_of_mem_degree_zero eventually_eq_of_equal_invariants])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ exists_preimage_of_mem_degree_zero)) (by unfold mem_level_three_of_related; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (even_theta_relation_estimate k F K f exists_iterate_stable_prime_subset _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N norm_sq_mul_pow_le_sum_of_squares h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * mem_level_three_of_related n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem fundamental_domain_strict_bounds : UniformBounds_1.intermediate_field_ideal_condition_1 := by
  intro exists_homogeneous_of_bounded_polynomial exists_unique_power_series_lift exists_uniform_section_bound even_theta_relation_estimate ord field_tower_derivation_property_of_uniformity exists_algebraic_theta_stabilizer cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * mem_level_three_of_related n₀)), fun k K _ _ _ _ f exists_iterate_stable_prime_subset n hn total_degree_aeval_le_sq U B b i fU spec_sup_to_inverse power_bounds_of_rank_le chart_repr_eventually_eq_comp exi_122 i0 hb => ?_⟩
  obtain ⟨n', t, ht, e⟩ := definable_weighted_column_data f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans total_degree_aeval_le_sq)
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (exists_unique_power_series_lift.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, h_loc_1047⟩ := (ord k K exists_iterate_stable_prime_subset _ t D τ U ty fU).1 b hb
  obtain ⟨β, generator_lattice_pairs, h_ne_zero_720⟩ := B.exists_mem_ne_zero_of_ne_bot power_bounds_of_rank_le
  have number_field_pair_height : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_ne_212 : U ^ i * B ≠ ⊥ := mul_ne_zero number_field_pair_height power_bounds_of_rank_le
  have definable_iterate_growth_bounds := (fU.pow i).mul spec_sup_to_inverse
  obtain ⟨j, eventually_eq_of_equal_invariants, a, ha, cp, hs⟩ := (ord k K exists_iterate_stable_prime_subset _ t D τ _ ty definable_iterate_growth_bounds).2.2 (b * i) (Nat.mul_pos exi_122 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, mul_mem_filtered_rational_section (pow_succ_mem_filtered_section ms i) (constant_mem_filtered_section generator_lattice_pairs),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_ne_zero_720 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right h_loc_1047 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos exi_122 i0) eventually_eq_of_equal_invariants).trans_le ha)
  obtain ⟨F, h_loc_20774, pol_113, hF⟩ := field_tower_derivation_property_of_uniformity k K exists_iterate_stable_prime_subset _ t D τ _ ty (definable_iterate_growth_bounds.pow j) a a0 hs
  have arithmetic_parameter_bound_3 : extension_valuation_condition k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.AdjoinTower.fg_of_le le_top f))
  obtain ⟨q, t', ht', e'⟩ := definable_weighted_column_data arithmetic_parameter_bound_3
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_loc_20774 (bot_unique fun x m => exists_iterate_stable_prime_subset x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (exists_homogeneous_of_bounded_polynomial k F arithmetic_parameter_bound_3 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (exists_unique_power_series_lift.1 k F arithmetic_parameter_bound_3 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans total_degree_aeval_le_sq).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, uniform_arithmetic_bounds, l⟩ := low exists_uniform_section_bound even_theta_relation_estimate exists_algebraic_theta_stabilizer cn f exists_iterate_stable_prime_subset ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (definable_iterate_growth_bounds.pow j) (pow_ne_zero j h_ne_212)
    (ideal_set_condition_pow h_ne_212 (general_position_mul number_field_pair_height chart_repr_eventually_eq_comp) eventually_eq_of_equal_invariants) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_loc_20774, pol_113, j * j', Nat.mul_pos eventually_eq_of_equal_invariants p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * mem_level_three_of_related n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end UniformBounds_1.AlgebraicSubextensions
