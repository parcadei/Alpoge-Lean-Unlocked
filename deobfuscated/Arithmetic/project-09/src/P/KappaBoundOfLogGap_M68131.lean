module

public import P.ValuationBoundOfLogGap_M16449
public import P.AdSqSubTwoISmulAdEqZero_M74502
public import P.InvariantSiegelFamily_M63356
import P.TendstoScaledValuesOfSubmoduleLimit_M32500

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
theorem interpolant_approximation {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SmallRangeSequence (y v)) :
    S.SquareCornerBounds (fun p => S.A.map_105 p.2 (S.exi_200 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _) (fun v => S.A.map_105 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine square_corner_bounds_of_dist_le_one ((auxiliary_representation_bounds one_le_two fun v => sequence_level_one_of_small_range (h v)).2.mono fun p hp => ?_)
  rwa [← spanning_family_indicator_eq] at hp
theorem exists_residue_witnesses {Z : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.prime_power_residue_family_condition Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.prime_scale_filter, Indep (fun ω α => E p α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension (q p.1) (l₁ p.1)) (stable_under_fiber_extension (q p.1) (l₂ p.1)))) ∧
      S.SquareCornerBounds (fun p => perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _)
          (fun v => homogeneous_frobenius_lift (S.ζ p) (E p) v ⊞₂ image_kernel_factorizations (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _) (homogeneous_frobenius_lift (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ local_measure_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair int_109.1 int_109.residue_family_of_bounds
  obtain ⟨I, hI⟩ := hE.exists_reindex_disjoint_dependencies
  have adm : ∀ v, S.SmallRangeSequence (S.rep (S.local_parameter Z v)) := fun v => (S.rep_limit_model _).1
  choose I' hI' using fun v i => ((adm v).fin i).polynomial_subalgebra_restriction
  choose q odd hq using fun i => exists_odd_nat_near (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => exists_reindex_disjoint_dependencies (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have dyadic_quadratic_valuation_bound : S.dist_le_of_observable_family_close q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, UltrafilterScale.log_modulus_le (hq.mono fun i h => h.2.2), S.log_scale_le_weight] with i h lq ⟨blo_104, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    dyadic_quadratic_valuation_bound.prime_power_modulus_comparison adm hd (fun i v => hI' v i _ ?_) (S.frobenius_lift_of_residue_bounds int_109 hz hE)⟩
  · exact PrimeLocalAnalysis.indep_of_disjoint_supports hp depends_on_pair_union ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem interpolant_norm_tendsto {Z : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.prime_power_residue_family_condition Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => MetricCone.isi_100 (perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _)
        (homogeneous_frobenius_lift (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.prime_scale_filter
      (𝓝 (S.rel_101 (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0 + Z 1)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_limit_model (S.local_parameter Z v)
  have lim := (S.tendsto_scaled_relation (rep 0) (rep 1) (rep 2)).comp R.tendsto_fst_ultrafilter
  have exists_eval_growth_lipschitz : S.SquareCornerBounds (fun p => residue_triple_value_1 S.A p.2 fun v => S.A.map_105 p.2 (S.rep (S.local_parameter Z v) p.1))
      fun p => residue_triple_value_1 S.A p.2 (homogeneous_frobenius_lift (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (interpolate_dist_and_size_le (S.A.res p.2).mass p.2 integral_block_form_injective _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.frobenius_lift_of_residue_bounds int_109 hz hE v)
  refine ((S.interpolant_approximation fun v => (rep v).1).trans exists_eval_growth_lipschitz).tendsto_scaled_values_of_submodule_limit ?_
  simp only [DenseRationalPlaceSystem.integrality_test_map_residue]
  exact lim

theorem kappa_bound_of_log_gap (hn : 0 < R.n) : ∀ (Z : Fin 2 → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, 0 < R.hom_100 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.rel_101 (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0 + Z 1)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z int_109 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, mab_100⟩ := S.exists_residue_witnesses int_109 hz
  have e := IsLittleO.tendsto_div_nhds_zero mab_100
  have N := S.interpolant_norm_tendsto int_109 hz hE
  have k := S.limit_value.comp R.tendsto_fst_ultrafilter
  have k₁ := S.prime_residue_compatibility_4.comp R.tendsto_fst_ultrafilter
  have g := R.tendsto_sqrt_inv_scale_zero.comp R.tendsto_fst_ultrafilter
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have exists_uniform_approximation_exponent := S.entropy_sqrt_bound (by positivity) (UltrafilterScale.log_modulus_le (hq.mono fun i h => h.2.2))
  filter_upwards [S.moment_bounds_of_normalization, hE.1, hi, tendsto_comap.eventually R.eventually_mem_factorization, R.tendsto_fst_ultrafilter.eventually
    (hq.and (exists_uniform_approximation_exponent.and ((UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 2).and (S.tendsto_scale_at_top.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, mutual_dependence_and_separation_1, analytic_at_of_local_condition⟩
  have complex_block_matrix : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.mem_exp_cover_of_bounds hw (by linarith)).2.2.2
  have scaled_corrections_mem_valuation_subring : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have definable_formula_exists_arrays : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' complex_block_matrix]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (uniformization_residue_estimate hζ hu)
  refine square_root_log_estimate analytic_at_of_local_condition f₁ f₂ (trace_bound_of_fiber_stability hζ hu definable_formula_exists_arrays hl hi hε (one_div_le_one_div_of_le two_pos mutual_dependence_and_separation_1) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((dist_translate_scaled_sum _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
