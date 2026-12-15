module

public import P.ExistsGroupFactorization_M33830

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

theorem mul_sub_le_of_abs_sub_le {a b Z S β m : ℝ} (hS : 0 ≤ S) (h_loc_8328 : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def prime_ideal_extension_step (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem fin_three_cast_injective_1 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (prime_ideal_extension_step k v : K) := by
  intro v w h
  simp only [prime_ideal_extension_step, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem translation_eq_projective_point_matrix (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1] = weighted_atlas_transform.projective_point_matrix (((prime_ideal_extension_step k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cast_int_matrix, prime_ideal_extension_step, weighted_atlas_transform.projective_point_matrix]

def tra_117 {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (prime_ideal_extension_step k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) : weighted_atlas_transform.Data_1 M k where
  g v := cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [cast_int_matrix, Matrix.det_fin_two]
  exists_uniform_weight_relation v w h e := h (hk (by simpa [cast_int_matrix, prime_ideal_extension_step, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem uniform_criterion_of_nonvanishing {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k)
    (hg : ∀ v, D.g v = cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.uniform_polynomial_criterion ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, cast_int_matrix, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n j k : ℕ} {lam η α : ℝ}
  (S : EquivariantResidueModel OrbitChartFamily n lam η)

theorem controlled_differential_dist_le (hk : k ≤ p) (D : weighted_atlas_transform.Data_1 OrbitChartFamily.M k)
    (hg : ∀ v, D.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.uniform_polynomial_criterion (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.exi_113 (Q, (1 : ℤ))) (S.exi_102 (int_109 p (prime_ideal_extension_step k) x Q)) ≤ ∑ v, dist (D.z v) (S.exi_102 (x v)) := by
  have hc := fin_three_cast_injective_1 (padic_matrix_set_transform p) p hk
  have h := diagonal_fiber_identity p hc OrbitChartFamily.mass D (fun v => (hg v).trans (translation_eq_projective_point_matrix _ v)) Q
  rw [Int.cast_one] at hQ
  rw [weighted_atlas_transform.Data_1.h, D.fiber_value_eq_of_criterion hQ] at h
  rw [Int.cast_one, ← h, EquivariantResidueModel.exi_102, ← hom_of_submodule_bounds p hc]
  exact dist_interpolate_int_le_sum p hc _ _ Q

def scaled_pair_sum {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) (j : ℕ) (α : ℝ) (E E' : characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  scale_tolerance η lam • (T.EquivariantPeriodMap j α E ⊞₂ T.G j E')

theorem scaled_pair_sum_estimate {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : characteristic_locus → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : OrbitChartFamily.M.F} {δ : ℝ}
    (h : ∀ E E', prime_power_residue_family_condition s E X → prime_power_residue_family_condition s E' Y → dist z (S.exi_102 (scaled_pair_sum S.T j α E E')) ≤ δ) (g : residue_coordinate_space)
    {E E' : characteristic_locus → ZMod (p ^ n)} (hE : prime_power_residue_family_condition s E (prime_power_lift_condition_reindex g X)) (hle_121 : prime_power_residue_family_condition s E' (prime_power_lift_condition_reindex g Y)) :
    dist (g • z) (S.exi_102 (scaled_pair_sum S.T j α E E')) ≤ δ := by
  have back : ∀ F : characteristic_locus → ZMod (p ^ n), prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ F) = F := fun F => by
    simpa using reindex_inv_reindex_1 g⁻¹ F
  have h₁ := (S.T.equivariant_intermediate_filtration j hj α hα).eqv g _ (hE.1.prime_power_lift_condition_reindex g⁻¹)
  have h₂ := (S.T.equivariant_filtration_of_le j hj.le).eqv g _ (hle_121.1.prime_power_lift_condition_reindex g⁻¹)
  rw [back] at h₁ h₂
  have e : scaled_pair_sum S.T j α E E' = g • scaled_pair_sum S.T j α (prime_power_lift_condition_reindex g⁻¹ E) (prime_power_lift_condition_reindex g⁻¹ E') := by
    rw [scaled_pair_sum, scaled_pair_sum, smul_comm g, smul_box_add, Tow_100.EquivariantPeriodMap, Tow_100.EquivariantPeriodMap, h₁, h₂]
  rw [e, EquivariantResidueModel.relation_map_smul, _root_.dist_smul]
  exact h _ _ (residue_condition_reindex_inv hE hX) (residue_condition_reindex_inv hle_121 hY)

theorem scaled_pair_sum_bound_1 {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ det_scaled_evaluations_eq_smul η) (hl : 0 ≤ lo η lam) {E E'} (hE : siegel_uniformization_1 E)
    (hle_121 : siegel_uniformization_1 E') : isi_100 (scaled_pair_sum T j α E E') ≤ 2 * lo η lam * √(n * det_scaled_evaluations_eq_smul η) := by
  rw [scaled_pair_sum, gauss_valuation_smul, scale_tolerance, Real.coe_toNNReal _ hl]
  nlinarith [uniformization_weighted_bound (T.EquivariantPeriodMap j α E) (T.G j E'), period_map_norm_le T hj hα hw hE, prime_measure_scale_bound T hj.le hw hle_121]

theorem real_parameter_bound_1 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h_le_8020 : 0 ≤ Z)
    (int_109 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_loc_6163 : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have complex_coordinates : η * τ ≤ 1 := by rwa [le_div_iff₀ h_loc_6163] at hη
  rw [← mul_le_mul_iff_of_pos_left h_loc_6163]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have h_le_6184 : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left complex_coordinates hA, mul_le_mul_of_nonneg_left int_109 (mul_nonneg h_loc_6163.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left h_le_6184 (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : NumberFieldApproximationData η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem tower_constants_estimate {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) :
    let x := fun v : Fin k => scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂
    (∀ v, (k * isi_100 (x v)) ^ 2 - isi_100 (int_109 p (prime_ideal_extension_step k) x Q) ^ 2 ≤
        2 * k * lo η lam * (specialize_at_vanishing_parameter η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * scale_tolerance η lam)⁻¹ • int_109 p (prime_ideal_extension_step k) x Q)
      (T.EquivariantPeriodMap j (α - 1 / k) (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ T.EquivariantPeriodMap j (1 / k) E₂) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (det_scaled_evaluations_eq_smul η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.exp_le_pow_mul_exp, hw.small]
  exact T.homogeneous_elimination_estimate_2 j hj k (prime_ideal_extension_step k) Q α E₁ E₂ (by omega) (fin_three_cast_injective_1 _ p hkp) hα₂ hα' hE

include hl
theorem dist_inv_smul_le_1 {h : OrbitChartFamily.M.F} {e : ℝ}
    (hh : dist h (S.exi_102 (int_109 p (prime_ideal_extension_step k) (fun v => scaled_pair_sum S.T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * scale_tolerance η lam)⁻¹ • h)
      (S.exi_102 (S.T.EquivariantPeriodMap j (α - 1 / k) (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ S.T.EquivariantPeriodMap j (1 / k) E₂)) ≤
      e + 2 * η * √(det_scaled_evaluations_eq_smul η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.lower_scale_ge]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h_loc_18223 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [hw.half_le_step, hw.pos]
  refine (dist_triangle _ (S.exi_102 (((k : ℝ≥0) * scale_tolerance η lam)⁻¹ • int_109 p (prime_ideal_extension_step k)
    (fun v => scaled_pair_sum S.T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [EquivariantResidueModel.map_nnreal_smul, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_mul, scale_tolerance,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [EquivariantResidueModel.dist_embedding_eq]
    refine ((tower_constants_estimate hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * det_scaled_evaluations_eq_smul η) ≤ 2 * √(det_scaled_evaluations_eq_smul η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt h_loc_18223]⟩
    rw [show 2 * η * √(det_scaled_evaluations_eq_smul η) = η * (2 * √(det_scaled_evaluations_eq_smul η)) by ring]
    have := hw.pos.le
    gcongr

theorem scaled_pair_local_tests {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(det_scaled_evaluations_eq_smul η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - isi_100 (scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂)| ≤ β)
    (hb : |b - isi_100 (int_109 p (prime_ideal_extension_step k) (fun v => scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * det_scaled_evaluations_eq_smul η) := by
  obtain ⟨h₁, -⟩ := tower_constants_estimate hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.lower_scale_ge]
  have h_loc_18223 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [hw.half_le_step, hw.pos]
  have hS := filtration_bound_le_sum p (fin_three_cast_injective_1 (padic_matrix_set_transform p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => isi_100 (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, isi_100 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, isi_100 (x v) ≤ 2 * lo η lam * (√n * √(det_scaled_evaluations_eq_smul η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact scaled_pair_sum_bound_1 T hj ⟨by linarith, hα'⟩ h_loc_18223 hlo (uniformization_shear_3 hE _) (uniform_pair_iff.1 hE).2.1
  have int_109 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at int_109
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := real_parameter_bound_1 (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => matrix_norm_nonneg _) int_109
  have hc := mul_sub_le_of_abs_sub_le (matrix_norm_nonneg _) hS hab hb (m := k * lo η lam * (specialize_at_vanishing_parameter η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt h_loc_18223] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.polynomial_point_condition
