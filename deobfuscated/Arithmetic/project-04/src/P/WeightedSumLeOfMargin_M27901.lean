module

public import P.ValuationEstimateOfLocalCoordinates_M45997
public import P.EventuallyAndOfFieldExtensions_M01521
public import P.InvariantFamilyUpdateAddSmul_M21092
import P.EventuallyOneLeScale_M11041
import P.MemPrimeFactorsIff_M08528

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
namespace PrimeMatrixWeight
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {f : ℕ → ℝ}

theorem eventually_le_scale_pow_succ {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop C, RealScaleEstimates.eventually_one_le_scale R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem weighted_sum_le_of_margin (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have exi_138 := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UltrafilterScale.index_tendsto_at_top (R := R))).eventually_ge_atTop C
  filter_upwards [hC, exi_138, RealScaleEstimates.eventually_one_le_scale R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem eventually_lambda_sq_le_tenth_power : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.bounded_basis_of_large_gap, RealScaleEstimates.eventually_one_le_scale R] with i hi blo_104
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem height_error_is_big_o {y} (h : S.SmallRangeSequence y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [eventually_lambda_sq_le_tenth_power S, RealScaleEstimates.eventually_one_le_scale R] with i hi blo_104
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendsto_const_div_scale_sq (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (RealScaleEstimates.tendsto_lambda_at_top_1 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_normalized_local_pairing (hP : (PadicComplexValuation.fin P).AffineRelationSystem R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.SubmoduleLimitModel y x.1) {n}
    (hn : S.torus_sequence_condition P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.exists_alg_closed_valuation_extension (.fin P)).modular_matrix_entry x (S.field_range_le_of_ratios_generate P n))) := by
  refine ((S.filter_of_affine_relations hP).tendsto_of_limit_model x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, ResidueDerivationData.theta_torsion_singleton, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem scaled_local_pairing_formula (hP : (PadicComplexValuation.fin P).AffineRelationSystem R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.SubmoduleLimitModel y x.1)
    (hy' : S.SubmoduleLimitModel y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).exists_fixed_tripotent_of_idempotent (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.exists_alg_closed_valuation_extension (.fin P)).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.fin P)).ν z))) := by
  obtain ⟨norm_sq_mul_pow_le_sum_of_squares, e⟩ := (S.filter_of_affine_relations hP).submodule_limit_compatibility z y' hy'
  rw [e]
  refine (tendsto_normalized_local_pairing hP hℓ hy norm_sq_mul_pow_le_sum_of_squares).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem finite_place_coordinate_estimate (x z : S.X) : R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.padic_point_relation (.fin P) x z := by
  have hy := S.rep_limit_model x
  have hy' := S.rep_limit_model z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', is_integral_of_jet_coordinates, h_loc_17569⟩ := hy'.1.range
  have both : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (S.rep x i) (ρ i + ρ' i + 1) ∧ weighted_atlas_transform.is_bounded_integral_filtration (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (is_integral_of_jet_coordinates i).mono (by omega)⟩
  have small := ResidueDerivationData.exists_bounded_integral_approximation (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [weighted_sum_le_of_margin ((hρ.add h_loc_17569).add (RealScaleEstimates.const_is_big_o_tenth_power R 1)), eventually_le_scale_pow_succ (height_error_is_big_o hy.1),
      eventually_le_scale_pow_succ (height_error_is_big_o hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UltrafilterScale.prime_sequence_coordinate_system small).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.filter_of_affine_relations hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendsto_normalized_local_pairing hP eq hy hn).add (tendsto_normalized_local_pairing hP eq hy' hn)).sub (tendsto_const_div_scale_sq S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_normalized_local_pairing (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, RealScaleEstimates.eventually_one_le_scale R] with i hi blo_104
  have col := S.d.local_gradient_error_le one_pos (hy.1.fin i) (hy'.1.fin i) (scale_radius_one_iff.2 (both i).1)
    (scale_radius_one_iff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ blo_104) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem differential_coordinates_prime_weight {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} (int_109 : EquivariantCone.Inv_100 R Z) :
    R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have encode_role_coordinates := UltrafilterScale.DifferentialCoordinateSystem.exists_ball_differentiable_scaled_chart count fun a _ => UltrafilterScale.DifferentialCoordinateSystem.exists_ball_differentiable_scaled_chart count fun b _ =>
    finite_place_coordinate_estimate (S.K Z a) (S.K Z b)
  exact (encode_role_coordinates.eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨h, hP⟩ =>
    S.valuation_estimate_of_local_coordinates.prime_weight_range_of_pairwise hP int_109 (S.valuation_estimate_of_local_coordinates.kernel_pair_condition hP int_109 dense h)

end PrimeMatrixWeight
end Ari_102.number_field_zeta_condition
