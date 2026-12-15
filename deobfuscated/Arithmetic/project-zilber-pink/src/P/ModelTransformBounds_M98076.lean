module

public import P.FlatUltrafilterModel_M04735
public import P.GaloisRowUpdate_M42384
public import P.DataReindexShift_M26028
public import P.TendstoSingleDepthWeight_M75561
public import P.MatrixReductionOfAuxiliaryBounds_M99299
public import P.EstimateAddLimitLeTranslate_M77331
public import P.ImageTopEqPower_M50779
public import P.EvApplyEqEvProj_M54162
public import P.MapAddLeSup_M69789
public import P.RankMapEvalEq_M72865
public import P.ThetaLevelEqOfStepValEq_M82686

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

def restrict_siegel_family (𝔟 : SaturatedSiegelFamilyData A.M) : Inv_100 (A.res P).M := fun e => A.red P (𝔟.b e)

theorem restricted_family_degree_bound (𝔟 : SaturatedSiegelFamilyData A.M) : (restrict_siegel_family P 𝔟).divisor_degree_bound := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), cast_int_matrix R (linear_form_mul_matrix a b e) = linear_form_mul_matrix (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [cast_int_matrix, Matrix.map_apply, linear_form_mul_matrix]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (linear_form_mul_matrix (a : prime_field_alg_closure P) (b : prime_field_alg_closure P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.relation_bound_map_int_matrix P (linear_form_mul_matrix a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : linear_form_mul_matrix α β e = α • linear_form_mul_matrix (1 : prime_field_alg_closure P) 0 e + β • linear_form_mul_matrix (0 : prime_field_alg_closure P) 1 e := by
    ext i j
    simp only [linear_form_mul_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (linear_form_mul_matrix α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (PolynomialMatrixMethods.map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · refine (int_102.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (int_102.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 0 1

def restrict_model (𝔟 : SaturatedSiegelFamilyData A.M) : SaturatedSiegelFamilyData (A.res P).M := SaturatedSiegelFamilyData.gen (restrict_siegel_family P 𝔟) (restricted_family_degree_bound P 𝔟)

theorem nonzero_pair_multiplier_bound {K : Type} [Field K] {M : Fin_101.{0} K} {a : Inv_100 M} (h : a.divisor_degree_bound) {ρ : ℝ}
    (hlg : ∀ e : ℕ, Fin_101.eta_100 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((a e).map (binary_monomial_row p e)) ≤ ρ := by
  set L := Fin_101.eta_100 (M := M) ((a e).map (binary_monomial_row p e))
  have step : ∀ j : ℕ, Fin_101.eta_100 (a (e + j)) + L ≤ Fin_101.eta_100 (a (e + j + 1)) := by
    intro j
    have h1 := MatrixPolynomials.bounded_multiplier_invariant (M := M) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) (e + j)) :=
      int_102.Sub.map_le_iff_le_comap_2.1 (h _ _ _)
    have h3 : (a e).map (binary_monomial_row p e) ≤ (a (e + j + 1)).map (binary_monomial_row p (e + j + 1)) :=
      MatrixPolynomials.eval_mem_complexity_filtration_1 h hp (by omega)
    have h4 := Fin_101.ratio_multiplier_mono h2
    have h5 := Fin_101.ratio_multiplier_mono h3
    linarith
  have ind : ∀ j : ℕ, j * L + Fin_101.eta_100 (a e) ≤ Fin_101.eta_100 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : Fin_101.eta_100 (a (e + (j + 1))) = Fin_101.eta_100 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := Fin_101.subspace_measure_nonneg_1 (a e)
    push_cast at *
    linarith
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem model_transform_bounds {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) :
    (restrict_model P 𝔟).polynomial_measure_principle ∧ (restrict_model P 𝔟).exi_111 = 𝔟.exi_111 ∧ (restrict_model P 𝔟).coefficient_bound_of_algebraic_independence ≤ 𝔟.coefficient_bound_of_algebraic_independence ∧
      ∀ e, restrict_siegel_family P 𝔟 e ≤ (restrict_model P 𝔟).b e := by
  have h0 : Fin_101.eta_100 (𝔟.b 0) = 0 := MatrixPolynomials.subspace_weight_empty_eq_zero _
  have hle : ∀ e : ℕ, Fin_101.eta_100 (restrict_siegel_family P 𝔟 e) ≤ e * 𝔟.exi_111 := by
    intro e
    have := 𝔟.rank_difference_bound (Nat.zero_le e)
    simp only [restrict_siegel_family, A.eventually_exists_bounded_ratio_multiplier_1]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have exi_115 : ∀ s e, Fin_101.eta_100 (M := (A.res P).M) ((restrict_siegel_family P 𝔟 e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ 𝔟.exi_111 :=
    fun s e => nonzero_pair_multiplier_bound (restricted_family_degree_bound P 𝔟) hle (one_point_factor_ne_zero s) e
  have hlg : ∀ e : ℕ, e * 𝔟.exi_111 - 𝔟.coefficient_bound_of_algebraic_independence ≤ Fin_101.eta_100 (restrict_siegel_family P 𝔟 e) := by
    intro e
    simp only [restrict_siegel_family, A.eventually_exists_bounded_ratio_multiplier_1]
    have := le_ciSup h e
    unfold SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedSiegelFamilyData.gen_mem_filtration (restricted_family_degree_bound P 𝔟) 𝔟.exi_111 𝔟.coefficient_bound_of_algebraic_independence exi_115 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem restrict_model_mono {𝔟 h_loc_9128 : SaturatedSiegelFamilyData A.M} (h : 𝔟 ≤ h_loc_9128) : restrict_model P 𝔟 ≤ restrict_model P h_loc_9128 := by
  rw [SaturatedSiegelFamilyData.le_iff_pointwise]
  intro e
  show (restrict_siegel_family P 𝔟).transform_siegel_family e ≤ (restrict_siegel_family P h_loc_9128).transform_siegel_family e
  rw [MatrixPolynomials.transform_eq_supremum_family, MatrixPolynomials.transform_eq_supremum_family]
  refine iSup_mono fun x => ?_
  exact int_102.Sub.monotone_setoid_comap _ ((A.red P).monotone (SaturatedSiegelFamilyData.le_iff_pointwise.1 h _))

theorem restrict_model_fiber_mono (p : prime_field_alg_closure P × prime_field_alg_closure P) : Monotone fun 𝔟 : SaturatedSiegelFamilyData A.M => (restrict_model P 𝔟).exi_113 p :=
  fun _ _ h => SaturatedSiegelFamilyData.fiber_bound_mono (restrict_model_mono P h) p

theorem constant_top_fiber {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) :
    (restrict_model P (SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit))).exi_113 p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := model_transform_bounds P (SaturatedSiegelFamilyData.const_condition_and_bound (⊤ : A.M.Sub Unit)).1
  apply PolynomialMatrixAction.eq_of_rank_le le_top
  rw [(restrict_model P _).fiber_rank_eq hp, hrk, SaturatedSiegelFamilyData.const_rank_eq, ← A.eventually_exists_bounded_ratio_multiplier_1 P (⊤ : A.M.Sub Unit), DenseRationalPlaceSystem.red_top]

theorem constant_bot_fiber (p : prime_field_alg_closure P × prime_field_alg_closure P) : (restrict_model P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit))).exi_113 p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := model_transform_bounds P (SaturatedSiegelFamilyData.const_condition_and_bound (⊥ : A.M.Sub Unit)).1
  rw [SaturatedSiegelFamilyData.const_rank_eq, Fin_101.bottom_weight_eq_zero] at hrk
  have hb : ∀ e, (restrict_model P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (restrict_model P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit))).rank_difference_bound (Nat.zero_le e)
    have h0 := MatrixPolynomials.subspace_weight_empty_eq_zero (M := (A.res P).M) ((restrict_model P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (PolynomialMatrixAction.eq_of_rank_le bot_le (by rw [Fin_101.bottom_weight_eq_zero]; linarith)).symm
  simp [SaturatedSiegelFamilyData.exi_113, hb]

open Classical in
def residue_pair_value_2 (c : FixedPairDecomposition A.M) (p : prime_field_alg_closure P × prime_field_alg_closure P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.complete_filtration_of_step _ (restrict_model_fiber_mono P p) (constant_top_fiber P hp) (constant_bot_fiber P p)).adjoint_sub_eq_smul_imaginary_unit else 0

theorem restrict_step_eq_step_restrict (c : FixedPairDecomposition A.M) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) (a : ℝ) :
    (residue_pair_value_2 P c p).step a = (restrict_model P (c.step a)).exi_113 p := by
  simp [residue_pair_value_2, hp]

theorem theta_level_eq_1 (c : FixedPairDecomposition A.M) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (residue_pair_value_2 P c p).exists_computable_theta_level = (c.exi_113 p').exists_computable_theta_level := by
  apply theta_level_eq_of_step_val_eq
  intro a
  rw [restrict_step_eq_step_restrict P c hp a, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, (restrict_model P _).fiber_rank_eq hp,
    (model_transform_bounds P (c.deg a)).2.1, show (c.exi_113 p').step a = (c.step a).exi_113 p' from IsCompleteFiltration.step_eq_1 _ a,
    (c.step a).fiber_rank_eq hp']

end com_125
