import P.UltrascaleBounds_M74046
import P.PrimeConditionChangePoint_M54083
import P.ExistsBoundedCounterexampleCondition_M60024

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem coordinate_data_zero {β : Type} [Fintype β] {V : β → residue_measure} {w : β → ℝ}
    {I : Finset prime_measure_index} (h : weighted_residue_measure_family_condition V w I) : modular_profile_condition V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, weighted_family_self])⟩

private theorem LevelParameters.LargeParameterBounds.measure_add_log_scale_le_prime_sum (hK : K.LargeParameterBounds) :
    K.measure_condition_3 + K.level.log_scale ≤ K.prime_sum_constant_3 := by
  have h1 := hK.degree_cost_le_iterate.2.2.1
  have h2 := hK.geometric_scale_separation hK.scale_j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.scale_j_pos.le (hK.q_pow_pos 60).le
  unfold LevelParameters.prime_sum_constant_3
  linarith

theorem LevelParameters.LargeParameterHypotheses.exists_prime_measure_configuration (h : K.LargeParameterHypotheses)
    (hs : BoundedGeneratorDepths K dep τ) : Nonempty (PrimeMeasureConfiguration K dep τ) := by
  have hN := h.large_parameter_bounds
  obtain ⟨h_arg_7383, I₁, -, h_le_924⟩ := finite_measure_criterion_2 (∅ : Finset prime_measure_index) (tagged_coordinate_weight K dep ∘ Sum.inl)
  obtain ⟨h_arg_10352, I₂, hdisj, h_le_7201⟩ := finite_measure_criterion_2 I₁ (tagged_coordinate_weight K dep ∘ Sum.inr)
  have h_loc_3692 := finite_measure_index_condition h_arg_7383 (tagged_coordinate_weight K dep ∘ Sum.inl) 0 0 h_arg_10352
      (fun _ _ => 0)
    (tagged_coordinate_weight K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ h_le_7201 hdisj (by intro b x y h; rfl) h_le_924.1
    (coordinate_data_zero h_le_924) (fun _ => le_rfl) (by simp [thi_100])
  have h_loc_16461 : modular_profile_condition (Sum.elim h_arg_7383 h_arg_10352) (tagged_coordinate_weight K dep) 0 := by
    convert h_loc_3692 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have h_loc_996 := finite_type_bound_1 _ _ _ h_loc_16461 ⟨_, lift_weight_coordinate_injective hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.finite_prime_family_spec (Sum.elim h_arg_7383 h_arg_10352 ∘ Sum.inl)
    (tagged_coordinate_weight K dep ∘ Sum.inl) (coordinate_radius K dep τ)
    (fun x => ⟨(tagged_coordinate_size_and_weight hN _).1,
      finite_type_estimate_1 _ _ _ (finite_type_bound_1 _ _ _ h_loc_16461 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (coordinate_card_bounds hN hs).2.1 (row_and_column_sum_bounds hN hs).1
  obtain ⟨yp, h_loc_4630, hyp, -⟩ := h.finite_prime_family_spec (Sum.elim h_arg_7383 h_arg_10352) (tagged_coordinate_weight K dep)
    (generator_weight_entry K dep τ)
        (fun x => ⟨(tagged_coordinate_size_and_weight hN x).1, finite_type_estimate_1 _ _ _ h_loc_16461 x⟩)
    (coordinate_card_bounds hN hs).1 (row_and_column_sum_bounds hN hs).2.1
  choose Θ hΘ using fun ω => h.finite_prime_family_spec (Sum.elim h_arg_7383 h_arg_10352 ∘ lift_weight_coordinate K dep τ)
    (tagged_coordinate_weight K dep ∘ lift_weight_coordinate K dep τ) (normalized_weight_family K dep τ ω)
    (fun x => ⟨(tagged_coordinate_size_and_weight hN _).1, finite_type_estimate_1 _ _ _ h_loc_996 x⟩)
    (coordinate_card_bounds hN hs).2.2 ((row_and_column_sum_bounds hN hs).2.2 ω)
  have hw : ∀ x : residue_data K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      extend_weight_by_zero K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_arg_7383 h_arg_10352
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjoint_span_image_1 := hdisj
    left_depends_on_primes := fun x => h_le_924.1 x
    depends_on_right := fun x => h_le_7201.1 x
    finite_index_condition_3 := h_loc_16461
    adapted_coordinate_data := h_loc_996
    left_representation := hy₀
    representation_data := hy₀.mixed_weight_reindex hN Sum.inl_injective (fun _ _ => rfl) hw
    local_section_value_2 := ⟨h_loc_4630, hyp⟩
    lie_representation_data := fun ω => (hΘ ω).2.1
    lie_representation := fun ω => (hΘ ω).2.1.mixed_weight_reindex hN (lift_weight_coordinate_injective hs)
      (lift_weight_spec ω).1 (lift_weight_spec ω).2 }⟩

private theorem PrimeMeasureConfiguration.residue_coordinate_minor_bounds (hK : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (R : PrimeMeasureConfiguration K dep τ) (β : FilteredNilpotentGenerators dep) (i : ℕ) (hi : i + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) :
    K.ResidueCoordinateMinorBounds R.Z (tagged_coordinate_weight K dep) (scaled_filtration_equivariant_le K dep β (i + 1)) (scaled_filtration_equivariant_le K dep β i)
      (generator_weight_entry K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (residue_index_bounds hs _).2.1
  have mul_vec_mem_kernel : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.finite_index_condition_3, fun δ => (tagged_coordinate_size_and_weight hK δ).2, (coordinate_card_bounds hK hs).1, ?_, ?_,
    R.local_section_value_2.1, R.local_section_value_2.2, ?_, (row_and_column_sum_bounds hK hs).2.1⟩
  · intro he
    have := (generator_index_injective hi1 mul_vec_mem_kernel he).2
    omega
  · rw [tagged_coordinate_weight_eq β mul_vec_mem_kernel, tagged_coordinate_weight_eq β hi1]
    have h1 := hK.measure_add_log_scale_le_prime_sum
    have h2 := hK.degree_cost_le_iterate.2.1
    push_cast
    linarith
  · have e1 : (fun j => generator_weight_entry K dep τ (scaled_filtration_equivariant_le K dep β (i + 1), j)) =
        coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (i + 1) := funext (coordinate_pair_weight_eq hs β hi)
    have e0 : (fun j => generator_weight_entry K dep τ (scaled_filtration_equivariant_le K dep β i, j)) =
        coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i := funext (coordinate_pair_weight_eq hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact coordinate_pair_weight_condition hs β i

theorem LevelParameters.LargeParameterHypotheses.exists_prime_power_of_size_bound (h : K.LargeParameterHypotheses) (hs : BoundedGeneratorDepths K dep τ)
    (R : PrimeMeasureConfiguration K dep τ) (nonneg_of_nonneg_on_cuts : List (ι → ℝ≥0)) (M : ℤ) (h_arg_14387 : nonneg_of_nonneg_on_cuts.length ≤ K.Q)
    (hM : M ≠ 0) (h_le_5587 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), PrimePowerLogWindow R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ nonneg_of_nonneg_on_cuts, R.prime_measure_weight_condition q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds
  have hN := h.large_parameter_bounds
  have hμ := hN.first_scale_nonneg
  have h_loc_22189 := prime_finset_card_bound K.level (Finset.univ : Finset (prime_residue_space_1 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + tagged_coordinate_weight K dep (scaled_filtration_equivariant_le K dep x.1 x.2) + K.measure_condition_3 ≤
        tagged_coordinate_weight K dep (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → residue_concentration_condition (A := A) (q := P) R.Z
        ((A.pl P).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1))
          (v (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (scaled_filtration_equivariant_le K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.number_field_rank_parameter 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1)
      · exact prime_index_criterion K.level _ _ _ _
          (h.prime_interval_of_minor_bounds (R.residue_coordinate_minor_bounds hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact prime_index_criterion K.level 0 _ _ _
          (prime_parameter_criterion K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.ArithmeticComplexityBounds (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.representation_data.1.local_data_add_nsmul hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num))
  have h_loc_2340 := prime_finset_card_bound K.level nonneg_of_nonneg_on_cuts.toFinset K.level.residue_scale
    (fun ω P => A.homogeneous_gradient_estimate P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => prime_index_criterion K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.lie_representation_data ω).1.low hN (hN.one_le_scale_pow 60))) le_rfl
      fun P _ hP => hP.1
  have h_loc_21147 := residue_exponential_estimate K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using h_le_5587)
  have projective_residue_value_3 := prime_cutoff_condition_holds K.level _ _ _ _ (prime_cutoff_condition_holds K.level _ _ _ _ h_loc_22189 h_loc_2340) h_loc_21147
  have hU : ((Finset.univ : Finset (prime_residue_space_1 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (coordinate_card_bounds hN hs).2.1
  have h_loc_1906 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.scale_pow_mono (show 1 ≤ 15 by norm_num)
  have hC : (nonneg_of_nonneg_on_cuts.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le nonneg_of_nonneg_on_cuts).trans h_arg_14387) h_loc_1906
  have h_le_6143 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.scale_pow_mono (show 1 ≤ 20 by norm_num))
      hN.scale_j_pos.le).trans hN.pow_mul_le_mu
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_q]) hμ
  have h_loc_14416 := mul_le_mul_of_nonneg_right hU hμ
  have h_le_1259 := mul_le_mul hC hN.prime_density_constant.2.1 hN.prime_density_constant.1 (hN.q_pow_pos 15).le
  have h_loc_18083 := mul_le_mul_of_nonneg_right (hN.hundred_mul_pow_le_pow (show 15 < 60 by norm_num)) hμ
  have h_loc_5460 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.q_pow_pos 15).le hμ
  obtain ⟨q, hq, ⟨h_mem_1460, h_loc_1915⟩, h_loc_19743, -⟩ :=
    prime_number_bound K.level _ _ projective_residue_value_3 (hN.lt_level_place_card (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.log_scale := (K.level.member_conditions_eq q hq).2
  have h_lt_1202 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have h_mem_2075 := hN.measure_add_log_scale_le_prime_sum
  have h_loc_9480 := hN.degree_cost_le_iterate.2.1
  have hzJ := hN.degree_cost_le_iterate.2.2.1
  have h_loc_1625 : K.prime_sum_constant_3 ≤ K.J := div_le_self hN.scale_j_pos.le (hN.one_le_scale_pow_1 13)
  set m := ⌊(K.prime_sum_constant_3 - K.measure_condition_3) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.prime_sum_constant_3 - K.measure_condition_3) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) h_lt_1202.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 - K.measure_condition_3 :=
    (le_div_iff₀ h_lt_1202).1 (Nat.floor_le hpos)
  have hlo : K.prime_sum_constant_3 - K.measure_condition_3 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_lt_1202).1 (Nat.lt_floor_add_one _)
  have h_lt_203 : 0 < m := Nat.floor_pos.2 ((one_le_div h_lt_1202).2 (by linarith))
  refine ⟨q, m, ⟨hq, h_lt_203, by linarith, hhi, fun β i hi => ?_⟩, h_loc_19743,
    fun ω hω => h_loc_1915 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (residue_index_bounds hs _).2.1)
  have weight_difference_bound : (m : ℝ) * Real.log (q : ℕ) + tagged_coordinate_weight K dep (scaled_filtration_equivariant_le K dep β i) + K.measure_condition_3 ≤
      tagged_coordinate_weight K dep (scaled_filtration_equivariant_le K dep β (i + 1)) := by
    rw [tagged_coordinate_weight_eq β hi1.le, tagged_coordinate_weight_eq β hi1]
    push_cast
    linarith
  exact h_mem_1460 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ weight_difference_bound (by linarith [hN.degree_cost_le_iterate.1])

end ExplicitBounds_1.RationalUltrascale
