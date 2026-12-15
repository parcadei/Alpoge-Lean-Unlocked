module

public import P.ModelTransformBounds_M98076

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

section DifferentialExactness
open Polynomial
variable {K : Type} [Field K]

theorem trunc_mul_trunc_1 {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem projective_point_matrix_coe (a : K) : projective_point_matrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem symmetric_power_entry_eq_coeff_1 (a : K) (e : ℕ) (i j : Fin e) :
    symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [projective_point_matrix_coe]
  simp [symmetric_power_matrix, matrix_row_polynomial, sub_eq_add_neg]

theorem symmetric_power_mul_trunc (a : K) (e : ℕ) :
    symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [symmetric_power_entry_eq_coeff_1]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [symmetric_power_entry_eq_coeff_1]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Fin.coe_castSucc, if_true, mul_one]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc ((X - C a) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
              simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ) (Polynomial.natDegree_X_sub_C_le a)
          _ < i := by omega
      · intro k _
        have : (i : ℕ) ≠ k := by omega
        simp [this]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
    simp [this]
  · simp

theorem is_unit_det_symmetric_power (s : OnePoint K) (e : ℕ) : IsUnit (symmetric_power_matrix (projective_point_matrix s) e).det :=
  isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero (by rw [det_projective_point_matrix]; exact one_ne_zero) e)

theorem rectangular_mul_trunc (a : K) (q e : ℕ) :
    induced_rectangular_matrix (projective_point_matrix (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = induced_rectangular_matrix (projective_point_matrix (a : OnePoint K)) q e := by
  have h1 := is_unit_det_symmetric_power (a : OnePoint K) (e + 1)
  have h0 := is_unit_det_symmetric_power (a : OnePoint K) e
  have key : (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e)⁻¹ := by
    calc (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e * (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) (e + 1))⁻¹ *
            (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e)⁻¹ := by
          rw [symmetric_power_mul_trunc]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (symmetric_power_matrix (projective_point_matrix (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold induced_rectangular_matrix
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc_1 (Or.inr (Nat.le_succ e))]

end DifferentialExactness

def kronecker_mul_vec_apply_1 (v : ZMod P) : prime_field_alg_closure P := ((v.val : ℕ) : prime_field_alg_closure P)

def exists_complex_point_of_maximal_ideal (v : ZMod P) : OnePoint (prime_field_alg_closure P) := (kronecker_mul_vec_apply_1 P v : OnePoint (prime_field_alg_closure P))

def model_fiber_subspace (𝔟 : SaturatedSiegelFamilyData A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q e)

def valuation_pow_degree_le_of_total_degree_le (𝔟 : SaturatedSiegelFamilyData A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.exi_111 - Fin_101.eta_100 (model_fiber_subspace P 𝔟 v q)

theorem trunc_mul_one {K : Type} [Field K] (e : ℕ) : linear_form_mul_matrix (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [linear_form_mul_matrix, trunc]

theorem induced_projective_matrix_identity (𝔟 : SaturatedSiegelFamilyData A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := restricted_family_degree_bound P 𝔟 0 1 e
  rw [trunc_mul_one] at hmul
  calc (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q e)
      = ((restrict_siegel_family P 𝔟 e).map (trunc (prime_field_alg_closure P) (e + 1) e)).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q (e + 1)) := by
        rw [int_102.Sub.ring_map_comp_compatible, exists_complex_point_of_maximal_ideal, rectangular_mul_trunc]
    _ ≤ (restrict_siegel_family P 𝔟 (e + 1)).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q (e + 1)) := int_102.Sub.map_monomial_1 _ hmul

theorem symmetric_power_truncation {K : Type} [Field K] {M : Fin_101.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (induced_rectangular_matrix (projective_point_matrix s) q e) = (S.exi_108 (symmetric_power_matrix (projective_point_matrix s) e)).map (trunc K q e) := by
  have hu := is_unit_det_symmetric_power s e
  unfold induced_rectangular_matrix
  rw [← int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem model_fiber_le_restricted_space {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (v : ZMod P) (q : ℕ) :
    model_fiber_subspace P 𝔟 v q ≤ (restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q := by
  refine iSup_le fun e => ?_
  rw [symmetric_power_truncation]
  unfold SaturatedSiegelFamilyData.exists_glued_residue_data
  exact le_iSup_of_le e (int_102.Sub.map_monomial_1 _ (int_102.Sub.monotone_setoid_comap _ ((model_transform_bounds P h).2.2.2 e)))

theorem ratio_multiplier_mono_2 {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    Fin_101.eta_100 S ≤ Fin_101.eta_100 T :=
  Fin_101.subspace_measure_strict_mono.monotone h

theorem tendsto_finite_rank_measure_2 (𝔟 : SaturatedSiegelFamilyData A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => Fin_101.eta_100 (M := (A.res P).M) ((restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q e)))
      Filter.atTop (nhds (Fin_101.eta_100 (model_fiber_subspace P 𝔟 v q))) := by
  have hmono := induced_projective_matrix_identity P 𝔟 v q
  have hle : ∀ e, (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q e) ≤ model_fiber_subspace P 𝔟 v q :=
    fun e => le_iSup (fun e => (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := Fin_101.tendsto_ratio_multiplier_1 _ hmono ⟨Fin_101.eta_100 (model_fiber_subspace P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact ratio_multiplier_mono_2 (hle e)⟩
  have h1 : Fin_101.eta_100 (model_fiber_subspace P 𝔟 v q) ≤ Fin_101.eta_100 b := ratio_multiplier_mono_2 (iSup_le hb)
  have h2 : Fin_101.eta_100 b ≤ Fin_101.eta_100 (model_fiber_subspace P 𝔟 v q) :=
    le_of_tendsto' ht fun e => ratio_multiplier_mono_2 (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem valuation_exponent_nonneg {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (v : ZMod P) (q : ℕ) : 0 ≤ valuation_pow_degree_le_of_total_degree_le P 𝔟 v q := by
  have hg : (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have h1 := ratio_multiplier_mono_2 (model_fiber_le_restricted_space P h v q)
  rw [(restrict_model P 𝔟).rank_glued_eq_mul hg q, (model_transform_bounds P h).2.1] at h1
  unfold valuation_pow_degree_le_of_total_degree_le
  linarith

theorem model_fiber_map_trunc_1 (𝔟 : SaturatedSiegelFamilyData A.M) (v : ZMod P) (q : ℕ) :
    (model_fiber_subspace P 𝔟 v (q + 1)).map (trunc (prime_field_alg_closure P) q (q + 1)) = model_fiber_subspace P 𝔟 v q := by
  unfold model_fiber_subspace
  rw [Fin_101.map_isup]
  refine iSup_congr fun e => ?_
  rw [int_102.Sub.ring_map_comp_compatible]
  unfold induced_rectangular_matrix
  rw [← Matrix.mul_assoc, trunc_mul_trunc_1 (Or.inl (Nat.le_succ q))]

theorem valuation_exponent_mono {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (v : ZMod P) : Monotone fun q => valuation_pow_degree_le_of_total_degree_le P 𝔟 v q := by
  have hg : (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := Fin_101.weight_eq_map_add_inf_ker (trunc (prime_field_alg_closure P) q (q + 1)) (model_fiber_subspace P 𝔟 v (q + 1))
  rw [model_fiber_map_trunc_1] at hsplit
  have blo_104 := Fin_101.weight_eq_map_add_inf_ker (trunc (prime_field_alg_closure P) q (q + 1)) ((restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (q + 1))
  rw [(restrict_model P 𝔟).map_trunc_residue_data hg (Nat.le_succ q), (restrict_model P 𝔟).rank_glued_eq_mul hg, (restrict_model P 𝔟).rank_glued_eq_mul hg,
    (model_transform_bounds P h).2.1] at blo_104
  have hk := ratio_multiplier_mono_2 (inf_le_inf_right (int_102.Sub.exi_108 (trunc (prime_field_alg_closure P) q (q + 1)) ⊥) (model_fiber_le_restricted_space P h v (q + 1)))
  push_cast at blo_104
  show valuation_pow_degree_le_of_total_degree_le P 𝔟 v q ≤ valuation_pow_degree_le_of_total_degree_le P 𝔟 v (q + 1)
  unfold valuation_pow_degree_le_of_total_degree_le
  push_cast
  linarith

theorem paired_integral_eq_one : (A.res P).M.paired_integrals_eq_diagonal = 1 := by
  have h1 : A.M.paired_integrals_eq_diagonal = 1 := by rw [← Fin_101.weight_integral_eq_double_sum]; exact PrimeLocalAnalysis.paired_integrals_unit A
  show Fin_101.eta_100 (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.reduction_top P, A.eventually_exists_bounded_ratio_multiplier_1 P]
  exact h1

theorem red_top (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.paired_integrals_eq_diagonal = 1 := by rw [← Fin_101.weight_integral_eq_double_sum]; exact PrimeLocalAnalysis.paired_integrals_unit A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := Fin_101.subspace_measure_strict_mono hlt
  rw [A.eventually_exists_bounded_ratio_multiplier_1 P, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, paired_integral_eq_one P, h1] at h
  exact lt_irrefl _ h

theorem reduction_bot_1 (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := Fin_101.subspace_measure_strict_mono hlt
  rw [A.eventually_exists_bounded_ratio_multiplier_1 P, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero] at h
  exact lt_irrefl _ h

theorem trunc_self {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem valuation_exponent_const_top (v : ZMod P) (q : ℕ) : valuation_pow_degree_le_of_total_degree_le P (SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.paired_integrals_eq_diagonal = 1 := by rw [← Fin_101.weight_integral_eq_double_sum]; exact PrimeLocalAnalysis.paired_integrals_unit A
  have hF : restrict_siegel_family P (SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [restrict_siegel_family, SaturatedSiegelFamilyData.const_top_apply, red_top]
  have blo_104 : model_fiber_subspace P (SaturatedSiegelFamilyData.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, symmetric_power_truncation, int_102.Sub.matrix_comap_top, trunc_self, int_102.Sub.map_one_1]
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [blo_104, Fin_101.rank_top_eq_card, paired_integral_eq_one P, SaturatedSiegelFamilyData.const_rank_eq, Fin_101.rank_top_eq_card, h1]
  simp

theorem valuation_exponent_const_bot (v : ZMod P) (q : ℕ) : valuation_pow_degree_le_of_total_degree_le P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have blo_104 : model_fiber_subspace P (SaturatedSiegelFamilyData.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [restrict_siegel_family, SaturatedSiegelFamilyData.const_bot_apply, reduction_bot_1, int_102.Sub.map_bot_1]
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [blo_104, SaturatedSiegelFamilyData.const_rank_eq]
  simp [Fin_101.bottom_weight_eq_zero]

theorem integrable_comp_step (c : FixedPairDecomposition A.M) (f : SaturatedSiegelFamilyData A.M → ℝ) (htop : f (SaturatedSiegelFamilyData.const ⊤) = 0)
    (hbot : f (SaturatedSiegelFamilyData.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have h_le_5392 : ∀ 𝔟 : SaturatedSiegelFamilyData A.M, 𝔟 ≤ SaturatedSiegelFamilyData.const ⊤ := fun 𝔟 =>
    SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_top_apply]; exact le_top
  have h_loc_21221 : ∀ 𝔟 : SaturatedSiegelFamilyData A.M, SaturatedSiegelFamilyData.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_bot_apply]; exact bot_le
  have house_zero_2 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedSiegelFamilyData.const ⊤ :=
        le_antisymm (h_le_5392 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedSiegelFamilyData.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_loc_21221 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, house_zero_2 a ha, norm_zero]

def valuation_neighborhood_condition (c : FixedPairDecomposition A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, valuation_pow_degree_le_of_total_degree_le P (c.step a) v q

theorem integrable_step_valuation (c : FixedPairDecomposition A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => valuation_pow_degree_le_of_total_degree_le P (c.step a) v q :=
  integrable_comp_step c (fun 𝔟 => valuation_pow_degree_le_of_total_degree_le P 𝔟 v q) (valuation_exponent_const_top P v q) (valuation_exponent_const_bot P v q)

theorem neighborhood_value_nonneg (c : FixedPairDecomposition A.M) (v : ZMod P) (q : ℕ) : 0 ≤ valuation_neighborhood_condition P c v q :=
  MeasureTheory.integral_nonneg fun a => valuation_exponent_nonneg P (c.deg a) v q

theorem valuation_neighborhood_monotone (c : FixedPairDecomposition A.M) (v : ZMod P) : Monotone fun q => valuation_neighborhood_condition P c v q := fun _ _ h_loc_18293 =>
  MeasureTheory.integral_mono (integrable_step_valuation P c v _) (integrable_step_valuation P c v _)
    fun a => valuation_exponent_mono P (c.deg a) v h_loc_18293

end com_125
