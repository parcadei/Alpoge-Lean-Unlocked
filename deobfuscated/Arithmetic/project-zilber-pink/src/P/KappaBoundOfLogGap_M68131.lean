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
private theorem square_corner_bounds_residue_triple {w w' : Fin 3 → S.local_approximation_bound} (h : ∀ v, S.SquareCornerBounds (w v) (w' v)) :
    S.SquareCornerBounds (fun p => residue_triple_value_1 S.A p.2 (w · p)) fun p => residue_triple_value_1 S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (interpolate_dist_and_size_le (S.A.res p.2).mass p.2 integral_block_form_injective (w · p) (w' · p) _).1

theorem interpolant_approximation {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SmallRangeSequence (y v)) :
    S.SquareCornerBounds (fun p => S.A.map_105 p.2 (S.exi_200 (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _) (fun v => S.A.map_105 p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine square_corner_bounds_of_dist_le_one (((auxiliary_representation_bounds (k := 1) (by norm_num) fun v => sequence_level_one_of_small_range (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact spanning_family_indicator_eq fun v => y v p.1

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
  obtain ⟨WeierstrassPolynomials_1, hIE⟩ := hE.exists_reindex_disjoint_dependencies
  choose q odd hq using fun i => exists_odd_nat_near (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy h_loc_6290 using fun v i => ((S.rep_limit_model (S.local_parameter Z v)).1.fin i).polynomial_subalgebra_restriction
  let I i := WeierstrassPolynomials_1 i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ eva_108 hd using fun i => exists_reindex_disjoint_dependencies (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.index_tendsto_at_top.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.dist_le_of_observable_family_close q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', UltrafilterScale.log_modulus_le (hq'.mono fun i h => h.2.2), S.log_scale_le_weight] with i h hl homogeneous_pred
    exact ⟨h.1, odd i, eva_108 i, hl.trans (mul_le_mul_of_nonneg_left homogeneous_pred.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨eva_108 i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact PrimeLocalAnalysis.indep_of_disjoint_supports hp depends_on_pair_union
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.prime_power_modulus_comparison (y := fun v => S.rep (S.local_parameter Z v)) (fun v => (S.rep_limit_model _).1) hd
      (fun i v => h_loc_6290 v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.frobenius_lift_of_residue_bounds int_109 hz hE v

theorem interpolant_norm_tendsto {Z : Fin 2 → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.prime_power_residue_family_condition Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => MetricCone.isi_100 (perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _)
        (homogeneous_frobenius_lift (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.prime_scale_filter
      (𝓝 (S.rel_101 (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0 + Z 1)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_limit_model (S.local_parameter Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => MetricCone.isi_100 (S.A.map_105 p.2 (S.exi_200 (S.rep (S.local_parameter Z 0) p.1)
      (S.rep (S.local_parameter Z 1) p.1) (S.rep (S.local_parameter Z 2) p.1))) / S.lam p.1) R.prime_scale_filter
      (𝓝 (S.rel_101 (S.local_parameter Z 0) (S.local_parameter Z 1) (S.local_parameter Z 2))) :=
    ((S.tendsto_scaled_relation (rep 0) (rep 1) (rep 2)).comp R.tendsto_fst_ultrafilter).congr fun p => by
      simp only [Function.comp_apply, DenseRationalPlaceSystem.integrality_test_map_residue]
  exact ((S.interpolant_approximation (y := fun v => S.rep (S.local_parameter Z v)) fun v => (rep v).1).trans
    (S.square_corner_bounds_residue_triple fun v => S.frobenius_lift_of_residue_bounds int_109 hz hE v)).tendsto_scaled_values_of_submodule_limit lim

theorem kappa_bound_of_log_gap (hn : 0 < R.n) : ∀ (Z : Fin 2 → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, 0 < R.hom_100 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.rel_101 (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 0 + Z 1)) (S.valuation_estimate_of_local_coordinates.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z int_109 _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, mab_100⟩ := S.exists_residue_witnesses int_109 hz
  set h0 : S.local_approximation_bound := fun p => perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _) (homogeneous_frobenius_lift (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.local_approximation_bound := fun p => local_measure_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (integral_block_form _)
    (fun v => homogeneous_frobenius_lift (S.ζ p) (E p) v ⊞₂ image_kernel_factorizations (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => MetricCone.isi_100 (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.hom_200 p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.valuation_specialization_of_integral_generator p.1 / (S.lam p.1 : ℝ) ^ 2
  have exi_138 := R.tendsto_fst_ultrafilter.eventually ((hq.and (R.index_tendsto_at_top.eventually_ge_atTop 2)).and
    ((S.entropy_sqrt_bound (by positivity) (UltrafilterScale.log_modulus_le (hq.mono fun i h => h.2.2))).and
      (S.tendsto_scale_at_top.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.prime_scale_filter, (2 * k p - 3 / 2 * (S.residue_eq_3 p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.moment_bounds_of_normalization, hE.1, hi, exi_138, tendsto_comap.eventually R.eventually_mem_factorization]
      with p hζ hu hind ⟨⟨⟨eva_108, h_arg_6493, _⟩, deriv_eq_sub_base_value⟩, ⟨transform_polynomial_pair, fL⟩, lp⟩ exists_group_factorization
    have exists_uniform_valuation_bound_of_is_algebraic := (R.mem_exp_cover_of_bounds exists_group_factorization (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast exists_uniform_valuation_bound_of_is_algebraic
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans exists_uniform_valuation_bound_of_is_algebraic).trans' (by norm_num))
    have rat_norm_inv_two_le_one : 2 ≤ q p.1 := by exact_mod_cast deriv_eq_sub_base_value.trans ((le_mul_of_one_le_right (by linarith) one).trans h_arg_6493)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := trace_bound_of_fiber_stability hζ hu rat_norm_inv_two_le_one eva_108 hind hε (one_div_le_one_div_of_le (by norm_num) deriv_eq_sub_base_value) le_rfl
    have hP := uniformization_residue_estimate hζ hu
    dsimp only at hP
    have height_bound_of_log_estimate := square_root_log_estimate (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) transform_polynomial_pair fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (ad_sq_sub_two_i_smul_ad_eq_zero (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (ad_sq_sub_two_i_smul_ad_eq_zero (S.ζ p) (E p)) := by
            gcongr
            exact (dist_translate_scaled_sum _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using height_bound_of_log_estimate
  have kl : Tendsto k R.prime_scale_filter (𝓝 S.κ) := S.limit_value.comp R.tendsto_fst_ultrafilter
  have admissible_polynomial_family_estimate : Tendsto g R.prime_scale_filter (𝓝 0) := R.tendsto_sqrt_inv_scale_zero.comp R.tendsto_fst_ultrafilter
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.prime_residue_compatibility_4.comp R.tendsto_fst_ultrafilter).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((mab_100.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.interpolant_norm_tendsto int_109 hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((admissible_polynomial_family_estimate.mul sq).add admissible_polynomial_family_estimate).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
