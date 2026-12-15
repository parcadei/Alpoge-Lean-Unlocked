module

public import P.InvariantSiegelFamily_M63356

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteCountingMeasure_1
open UltrafilterScale

variable {R : UltrafilterScale} {τ : Type} [Fintype τ]

theorem filtered_lift_smul {Y : prime_residue_family} {N N' : ℕ → ℝ} (h : R.rooted_direction_relation Y N) {u : prime_measure_index_1}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.rooted_direction_relation (u • Y) N' := by
  refine admissible_error_sequence.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem joint_law_eq_product {Z : prime_residue_family} {V : τ → prime_residue_family} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.joint_vs_product_residue_error Z V)
    (β : τ) : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, V β i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (V β i))) := by
  refine admissible_error_sequence.mono h (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, fun α => V α i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_loc (l i)).prodMk (measurable_of_locally_constant_coords (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_of_locally_constant_coords (l' · i))] at this

theorem locus_weight_bound_add_smul {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_vs_product_residue_error Z V) (u : prime_measure_index_1) (β : τ) (hb : R.rooted_direction_relation (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.locus_weight_bound (Z + u • V β) z ∧ R.joint_vs_product_residue_error (Z + u • V β) V :=
  filtered_model_lift_of_exp_bound h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem locus_weight_bound_of_compatible {Z Z' : prime_residue_family} {z} (h : R.locus_weight_bound Z z) (l : ∀ i, Loc (Z' i)) (e : R.residue_family_compatible Z Z') :
    R.locus_weight_bound Z' z :=
  prime_residue_bounds.residue_condition_of_compatible h (fun _ => l) (residue_families_compatible_of_pointwise h.1 (fun _ => l) fun _ => e)

theorem residue_compatible_add_left (V : prime_residue_family) {Z Z' : prime_residue_family} (e : R.residue_family_compatible Z Z') : R.residue_family_compatible (V + Z) (V + Z') :=
  admissible_error_sequence.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem prime_residue_bounds_swap {X Y : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) : R.prime_residue_bounds ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem prime_residue_bounds_translate {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_vs_product_residue_error Z V) (β : τ) {v} (wed_100 : R.locus_weight_bound (V β) v) : R.prime_residue_bounds ![Z, V β] ![z, v] :=
  FinitePrimeMeasures.prime_residue_bounds_pair_1 h wed_100 (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem eventually_pow_mul_exp_le {u : prime_measure_index_1} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, index_tendsto_at_top.eventually_ge_atTop 1]
      with i h₁ h₂ blo_104
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) blo_104
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem short_vector_count_nonneg (𝔭 : PadicComplexValuation) (i : ℕ) : 0 ≤ 𝔭.encard_ge_of_short_vector i := by
  cases 𝔭 <;> simp [PadicComplexValuation.encard_ge_of_short_vector]

noncomputable abbrev scaled_filtration_equivariant_le (R : UltrafilterScale) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem one_le_base_scale_of_one_le_major_scale {i : ℕ} (blo_104 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ blo_104).trans (Nat.le_ceil _)

theorem one_le_scaled_block_weight {i : ℕ} (blo_104 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_base_scale_of_one_le_major_scale blo_104)

theorem exp_scaled_bound_eq_product {i : ℕ} (blo_104 : 1 ≤ R.J i) : Real.exp (scaled_filtration_equivariant_le R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (one_le_scaled_block_weight blo_104))

theorem depth_adjusted_limit : Tendsto (fun i => scaled_filtration_equivariant_le R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have exh_100 : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (index_tendsto_at_top (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ exh_100
  · filter_upwards [index_tendsto_at_top.eventually_ge_atTop 1] with i blo_104
    exact div_nonneg (Real.log_nonneg (one_le_scaled_block_weight blo_104)) (zero_le_one.trans blo_104)
  · filter_upwards [index_tendsto_at_top.eventually_ge_atTop 2] with i blo_104
    have hJ1 : 1 ≤ R.J i := one_le_two.trans blo_104
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (one_le_scaled_block_weight hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem valuation_coordinate_add_scaled {z : ℕ → ℝ} (h : R.max_valuation_eq_pow_mul_max_valuation z) (k : ℕ) : R.max_valuation_eq_pow_mul_max_valuation fun i => z i + k * scaled_filtration_equivariant_le R i := by
  refine (valuation_and_vanishing_of_limit ?_ h.homogeneous_vanishing_bound_nonneg.2 ?_).1
  · filter_upwards [h.1, index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (one_le_scaled_block_weight blo_104))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendsto_of_controlled_product.add (depth_adjusted_limit.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem affine_relations_of_eventual_factorization (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) : (PadicComplexValuation.fin P).AffineRelationSystem R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104 using (R.mem_exp_cover_of_bounds hi blo_104).1.two_le
  · filter_upwards [hP, index_tendsto_at_top.eventually_ge_atTop 2] with i hi blo_104
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((algebraic_relation_of_cofinite_specializations (PadicComplexValuation.fin P).u i : ℤ) : ℝ)| = P i := by simp [PadicComplexValuation.u]
      _ ≤ 2 * R.J i ^ 10 := (R.mem_exp_cover_of_bounds hi (one_le_two.trans     blo_104)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact blo_104.trans parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem eventually_prime_pow_le_exp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, index_tendsto_at_top.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp index_tendsto_at_top).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz blo_104 exh_100
  obtain ⟨hprime, -, height_linear_forms_le, -⟩ := R.mem_exp_cover_of_bounds hi (one_le_two.trans blo_104)
  have hpos : 0 < R.J i := two_pos.trans_le blo_104
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact height_linear_forms_le.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right exh_100 (Real.log_nonneg (one_le_two.trans blo_104)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def exists_factor_cyclic_quotient (Q : ℕ → ℕ) (X X₂ : prime_residue_family) : prime_residue_family := fun i ω => (X₂ i ω - X i ω) / Q i

theorem local_factor_quotient (Q : ℕ → ℕ) {X X₂ : prime_residue_family} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (exists_factor_cyclic_quotient Q X X₂ i) :=
  ((l i).exi_114 (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem residue_compatible_of_preorder {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X X₂) : R.residue_family_compatible X₂ (X + algebraic_relation_of_cofinite_specializations Q • exists_factor_cyclic_quotient Q X X₂) := by
  refine admissible_error_sequence.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem filtered_model_lift_of_exp_bound_1 (Q : ℕ → ℕ) {X X₂ : prime_residue_family} {z} (h : R.locus_weight_bound X z) (h₂ : R.locus_weight_bound X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.rooted_direction_relation (exists_factor_cyclic_quotient Q X X₂) N := by
  refine admissible_error_sequence.mono' (admissible_error_sequence.add h.rank_preserving_evaluation_bound h₂.rank_preserving_evaluation_bound) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(exists_factor_cyclic_quotient Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(exists_factor_cyclic_quotient Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end Ari_102.number_field_zeta_condition.FiniteCountingMeasure_1
