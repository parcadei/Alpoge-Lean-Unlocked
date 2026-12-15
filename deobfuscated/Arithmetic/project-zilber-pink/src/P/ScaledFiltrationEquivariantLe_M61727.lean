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
  refine measureReal_mono fun ω (hω : N' i < _) => ?_
  simp only [smul_residue_family_apply, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

theorem joint_law_eq_product {Z : prime_residue_family} {V : τ → prime_residue_family} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i))
    (h : R.joint_vs_product_residue_error Z V) (β : τ) :
    R.admissible_error_sequence fun i =>
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, V β i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (V β i))) := by
  refine admissible_error_sequence.mono h (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have hV := measurable_of_locally_constant_coords (l' · i)
  have key := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, fun α => V α i ω))
    ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map fun ω α => V α i ω)) (Prod.map id fun x : τ → ℤ => x β)
  rw [Measure.map_map Measurable.of_discrete ((measurable_of_loc (l i)).prodMk hV),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete hV] at key
  exact key

theorem locus_weight_bound_add_smul {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_vs_product_residue_error Z V) (u : prime_measure_index_1) (β : τ)
    (hb : R.rooted_direction_relation (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.locus_weight_bound (Z + u • V β) z ∧ R.joint_vs_product_residue_error (Z + u • V β) V :=
  filtered_model_lift_of_exp_bound h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem locus_weight_bound_of_compatible {Z Z' : prime_residue_family} {z} (h : R.locus_weight_bound Z z) (l : ∀ i, Loc (Z' i))
    (e : R.residue_family_compatible Z Z') : R.locus_weight_bound Z' z :=
  prime_residue_bounds.residue_condition_of_compatible h (fun _ => l) (residue_families_compatible_of_pointwise h.1 (fun _ => l) fun _ => e)

theorem residue_compatible_add_left (V : prime_residue_family) {Z Z' : prime_residue_family} (e : R.residue_family_compatible Z Z') : R.residue_family_compatible (V + Z) (V + Z') := by
  simpa only [residue_family_compatible, Pi.add_apply, ne_eq, add_right_inj] using e

theorem prime_residue_bounds_swap {X Y : prime_residue_family} {x y} (h : R.prime_residue_bounds ![X, Y] ![x, y]) :
    R.prime_residue_bounds ![Y, X] ![y, x] := by
  convert h.comp (Equiv.swap (0 : Fin 2) 1).toEmbedding using 1 <;>
    funext j <;> fin_cases j <;> rfl

theorem prime_residue_bounds_translate {Z : prime_residue_family} {z} {V : τ → prime_residue_family} (h : R.locus_weight_bound Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_vs_product_residue_error Z V) (β : τ) {v} (wed_100 : R.locus_weight_bound (V β) v) : R.prime_residue_bounds ![Z, V β] ![z, v] := by
  have ho := prime_residue_bounds.option wed_100 h (hi.comp (h.1 ()) l fun (_ : Unit) _ x => x β)
  let e : Fin 2 ↪ Option Unit :=
    ⟨![none, some ()], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert ho.comp e using 1 <;> funext j <;> fin_cases j <;> rfl

theorem eventually_pow_mul_exp_le {u : prime_measure_index_1} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  have step : ∀ k ≤ r, ∀ᶠ i in (R.U : Filter ℕ),
      (u i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
    intro k
    induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => by simp
    | succ k ih =>
      intro hk
      filter_upwards [ih (by omega), h k (by omega), index_tendsto_at_top.eventually_ge_atTop 1]
        with i a b blo_104
      have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
      have hx : (u i : ℝ) * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) :=
        (le_mul_of_one_le_left (by positivity) blo_104).trans (by simpa only [mul_assoc] using b)
      calc (u i : ℝ) ^ (k + 1) * Real.exp (z (k + 1) i)
          = (u i : ℝ) ^ k * ((u i : ℝ) * Real.exp (z (k + 1) i)) := by ring
        _ ≤ (u i : ℝ) ^ k * Real.exp (z k i) := by gcongr
        _ ≤ _ := a
  filter_upwards [step r le_rfl] with i hi
  have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
  simpa [Pi.pow_apply, abs_pow, abs_of_nonneg hu'] using hi

theorem short_vector_count_nonneg (𝔭 : PadicComplexValuation) (i : ℕ) : 0 ≤ 𝔭.encard_ge_of_short_vector i := by
  cases 𝔭 <;> simp [PadicComplexValuation.encard_ge_of_short_vector, algebraic_relation_of_cofinite_specializations]

noncomputable abbrev scaled_filtration_equivariant_le (R : UltrafilterScale) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem one_le_base_scale_of_one_le_major_scale {i : ℕ} (blo_104 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i :=
  (one_le_pow₀ blo_104).trans (Nat.le_ceil _)

theorem one_le_scaled_block_weight {i : ℕ} (blo_104 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i := by
  have h₁ := one_le_base_scale_of_one_le_major_scale blo_104
  have h₂ : 1 ≤ R.J i ^ 2 := one_le_pow₀ blo_104
  nlinarith

theorem exp_scaled_bound_eq_product {i : ℕ} (blo_104 : 1 ≤ R.J i) : Real.exp (scaled_filtration_equivariant_le R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (by linarith [one_le_scaled_block_weight blo_104])

theorem depth_adjusted_limit : Tendsto (fun i => scaled_filtration_equivariant_le R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have exh_100 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (index_tendsto_at_top (R := R))).const_mul 13
  rw [mul_zero] at exh_100
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exh_100 ?_ ?_ <;>
    filter_upwards [index_tendsto_at_top.eventually_ge_atTop 4] with i blo_104
  · exact div_nonneg (Real.log_nonneg (one_le_scaled_block_weight (by linarith))) (by linarith)
  have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R.J i ^ 10 by positivity)
    have := one_le_pow₀ (n := 10) (show 1 ≤ R.J i by linarith)
    unfold UltrafilterScale.P₀
    linarith
  have hle : scaled_filtration_equivariant_le R i ≤ Real.log (R.J i ^ 13) := Real.log_le_log
    (by linarith [one_le_scaled_block_weight (R := R) (i := i) (by linarith)])
    (by nlinarith [pow_pos (show 0 < R.J i by linarith) 12])
  rw [Real.log_pow] at hle
  simp only [Function.comp_apply, id, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

theorem valuation_coordinate_add_scaled {z : ℕ → ℝ} (h : R.max_valuation_eq_pow_mul_max_valuation z) (k : ℕ) :
    R.max_valuation_eq_pow_mul_max_valuation fun i => z i + k * scaled_filtration_equivariant_le R i := by
  obtain ⟨h0, c, hc, h1⟩ := h
  have ht := (depth_adjusted_limit (R := R)).const_mul (k : ℝ)
  rw [mul_zero] at ht
  refine ⟨?_, (c + 2) / 2, by linarith, ?_⟩ <;>
    filter_upwards [h0, h1, index_tendsto_at_top.eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 - c) / 2 by linarith))] with i a b blo_104 d
  · have := Real.log_nonneg (one_le_scaled_block_weight blo_104)
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at d
  nlinarith

variable {P : ℕ → ℕ}

private theorem prime_le_scale_pow_eleven {i p : ℕ} (hp : p ∈ R.exists_group_factorization i) (blo_104 : 2 ≤ R.J i) :
    (p : ℝ) ≤ R.J i ^ 11 := by
  nlinarith [(R.mem_exp_cover_of_bounds hp (by linarith)).2.2.1, pow_pos (show 0 < R.J i by linarith) 10]

theorem affine_relations_of_eventual_factorization (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) : (PadicComplexValuation.fin P).AffineRelationSystem R := by
  refine ⟨hP.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h => by cases h⟩
  filter_upwards [hP, index_tendsto_at_top.eventually_ge_atTop 2] with i hi blo_104
  rw [show (11 : ℝ) * R.J i = ((11 : ℕ) : ℝ) * R.J i by norm_num, Real.exp_nat_mul]
  simp only [algebraic_relation_of_cofinite_specializations, PadicComplexValuation.u, Int.cast_natCast, Nat.abs_cast]
  exact (prime_le_scale_pow_eleven hi blo_104).trans (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (R.J i)]) 11)

theorem eventually_prime_pow_le_exp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) {z : ℕ → ℝ}
    (hz : R.max_valuation_eq_pow_mul_max_valuation z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, index_tendsto_at_top.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp index_tendsto_at_top).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)]
    with i hi stable_subspace_of_commuting_span blo_104 (hL : _ ≤ Real.log (R.J i))
  refine ⟨Nat.one_le_pow _ _ (Finset.mem_filter.1 hi).2.pos, ?_⟩
  calc R.J i * ((P i ^ r : ℕ) : ℝ) ≤ R.J i * (R.J i ^ 11) ^ r := by
        push_cast; gcongr; exact prime_le_scale_pow_eleven hi blo_104
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 (by
        nlinarith [show R.ultrafilter_scale_value i = Real.log (R.J i) ^ 2 from rfl,
          Real.log_nonneg (by linarith : (1 : ℝ) ≤ R.J i)])

def exists_factor_cyclic_quotient (Q : ℕ → ℕ) (X X₂ : prime_residue_family) : prime_residue_family := fun i ω => (X₂ i ω - X i ω) / Q i

theorem local_factor_quotient (Q : ℕ → ℕ) {X X₂ : prime_residue_family} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (exists_factor_cyclic_quotient Q X X₂ i) :=
  ((l₂ i).exi_114 (l i)).comp fun p => (p.1 - p.2) / (Q i : ℤ)

theorem residue_compatible_of_preorder {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X X₂) :
    R.residue_family_compatible X₂ (X + algebraic_relation_of_cofinite_specializations Q • exists_factor_cyclic_quotient Q X X₂) := by
  refine admissible_error_sequence.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  simp only [Pi.add_apply, smul_residue_family_apply, exists_factor_cyclic_quotient, algebraic_relation_of_cofinite_specializations, Int.mul_ediv_cancel' hc.dvd]
  ring

theorem filtered_model_lift_of_exp_bound_1 (Q : ℕ → ℕ) {X X₂ : prime_residue_family} {z} (h : R.locus_weight_bound X z) (h₂ : R.locus_weight_bound X₂ z)
    {N : ℕ → ℝ} (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) :
    R.rooted_direction_relation (exists_factor_cyclic_quotient Q X X₂) N := by
  refine admissible_error_sequence.mono' (h.rank_preserving_evaluation_bound.add h₂.rank_preserving_evaluation_bound) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
  have hq : |exists_factor_cyclic_quotient Q X X₂ i ω| ≤ |X₂ i ω| + |X i ω| :=
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  have hq' : |(exists_factor_cyclic_quotient Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ)| + |(X i ω : ℝ)| := by exact_mod_cast hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

end Ari_102.number_field_zeta_condition.FiniteCountingMeasure_1
