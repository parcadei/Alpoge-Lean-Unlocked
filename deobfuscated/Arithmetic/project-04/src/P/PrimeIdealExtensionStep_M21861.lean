module

public import P.ExistsGroupFactorization_M78171

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open MetricCone

theorem mul_sub_le_of_abs_sub_le {a b Z S β m : ℝ} (hS : 0 ≤ S) (h_loc_8328 : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 h_loc_8328)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left h_loc_8328 hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def prime_ideal_extension_step (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem fin_three_cast_injective_1 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (prime_ideal_extension_step k v : K) := fun v w h => by
  simp only [prime_ideal_extension_step, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem translation_eq_projective_point_matrix (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1] = weighted_atlas_transform.projective_point_matrix (((prime_ideal_extension_step k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weighted_atlas_transform.projective_point_matrix, cast_int_matrix, prime_ideal_extension_step]

def tra_117 {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (hk : Function.Injective fun v => (prime_ideal_extension_step k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) : weighted_atlas_transform.Data_1 M k where
  g v := cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [cast_int_matrix, Matrix.det_fin_two]
  exists_uniform_weight_relation v w h e := h (hk (by simpa [cast_int_matrix, prime_ideal_extension_step, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem uniform_criterion_of_nonvanishing {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k)
    (hg : ∀ v, D.g v = cast_int_matrix K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.uniform_polynomial_criterion ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, cast_int_matrix] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n j k : ℕ} {lam η α : ℝ} (S : EquivariantResidueModel OrbitChartFamily n lam η)

theorem controlled_differential_dist_le (hk : k ≤ p) (D : weighted_atlas_transform.Data_1 OrbitChartFamily.M k) (hg : ∀ v, D.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.uniform_polynomial_criterion (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.exi_113 (Q, (1 : ℤ))) (S.exi_102 (int_109 p (prime_ideal_extension_step k) x Q)) ≤ ∑ v, dist (D.z v) (S.exi_102 (x v)) := by
  have hc := fin_three_cast_injective_1 (AlgebraicClosure (ZMod p)) p hk
  have e : D.exi_113 (Q, (1 : ℤ)) = int_109 p (prime_ideal_extension_step k) D.z Q := by
    rw [diagonal_fiber_identity p hc OrbitChartFamily.mass D (fun v => (hg v).trans (translation_eq_projective_point_matrix _ v)), ← D.fiber_value_eq_of_criterion hQ, Int.cast_one]
  rw [e, EquivariantResidueModel.exi_102, ← hom_of_submodule_bounds p hc]
  exact dist_interpolate_int_le_sum p hc _ _ Q

def scaled_pair_sum {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) (j : ℕ) (α : ℝ) (E E' : characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  scale_tolerance η lam • (T.EquivariantPeriodMap j α E ⊞₂ T.G j E')

theorem scaled_pair_sum_estimate {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : characteristic_locus → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : OrbitChartFamily.M.F} {δ : ℝ} (h : ∀ E E', prime_power_residue_family_condition s E X → prime_power_residue_family_condition s E' Y → dist z (S.exi_102 (scaled_pair_sum S.T j α E E')) ≤ δ) (g : residue_coordinate_space)
    {E E' : characteristic_locus → ZMod (p ^ n)} (hE : prime_power_residue_family_condition s E (prime_power_lift_condition_reindex g X)) (hle_121 : prime_power_residue_family_condition s E' (prime_power_lift_condition_reindex g Y)) :
    dist (g • z) (S.exi_102 (scaled_pair_sum S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (residue_condition_reindex_inv hE hX) (residue_condition_reindex_inv hle_121 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.relation_map_smul, scaled_pair_sum, scaled_pair_sum, smul_comm, smul_box_add, (equivariant_period_map_filtration S.T hj hα).eqv _ _ hE.1,
    (S.T.equivariant_filtration_of_le j hj.le).eqv _ _ hle_121.1]

theorem scaled_pair_sum_bound_1 {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ det_scaled_evaluations_eq_smul η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') :
    isi_100 (scaled_pair_sum T j α E E') ≤ 2 * lo η lam * √(n * det_scaled_evaluations_eq_smul η) := by
  rw [scaled_pair_sum, gauss_valuation_smul, scale_tolerance, Real.coe_toNNReal _ hl]
  have := (uniformization_weighted_bound _ _).trans (add_le_add (period_map_norm_le T hj hα hw hE) (prime_measure_scale_bound T hj.le hw hle_121))
  nlinarith

theorem real_parameter_bound_1 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h_le_8020 : 0 ≤ Z) (int_109 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_le_4907 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : NumberFieldApproximationData η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem tower_constants_estimate {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) :
    let x := fun v : Fin k => scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂
    (∀ v, (k * isi_100 (x v)) ^ 2 - isi_100 (int_109 p (prime_ideal_extension_step k) x Q) ^ 2 ≤ 2 * k * lo η lam * (specialize_at_vanishing_parameter η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * scale_tolerance η lam)⁻¹ • int_109 p (prime_ideal_extension_step k) x Q)
      (T.EquivariantPeriodMap j (α - 1 / k) (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ T.EquivariantPeriodMap j (1 / k) E₂) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.homogeneous_elimination_estimate_2 j hj k (prime_ideal_extension_step k) Q α E₁ E₂ (by omega) (fin_three_cast_injective_1 _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.exp_le_pow_mul_exp, hw.small]

include hl
theorem dist_inv_smul_le_1 {h : OrbitChartFamily.M.F} {e : ℝ}
    (hh : dist h (S.exi_102 (int_109 p (prime_ideal_extension_step k) (fun v => scaled_pair_sum S.T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * scale_tolerance η lam)⁻¹ • h) (S.exi_102 (S.T.EquivariantPeriodMap j (α - 1 / k) (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ S.T.EquivariantPeriodMap j (1 / k) E₂)) ≤
      e + 2 * η * √(det_scaled_evaluations_eq_smul η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.lower_scale_ge]
  have h₁ := (tower_constants_estimate hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist_embedding_eq, S.map_nnreal_smul] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, scale_tolerance, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * det_scaled_evaluations_eq_smul η) ≤ 2 * √(det_scaled_evaluations_eq_smul η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * det_scaled_evaluations_eq_smul η) / k ≤ η * (2 * √(det_scaled_evaluations_eq_smul η)) / k := by gcongr
      _ = _ := by ring

theorem scaled_pair_local_tests {W : prime_measure_space_2 p} (T : Tow_100 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(det_scaled_evaluations_eq_smul η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - isi_100 (scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂)| ≤ β)
    (hb : |b - isi_100 (int_109 p (prime_ideal_extension_step k) (fun v => scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * det_scaled_evaluations_eq_smul η) := by
  set x := fun v : Fin k => scaled_pair_sum T j α (homogeneous_gluing_base_change E₁ E₂ (prime_ideal_extension_step k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.lower_scale_ge]
  have hw0 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [hw.half_le_step, hw.pos]
  have h_le_8020 : 0 ≤ ∑ v, isi_100 (x v) := Finset.sum_nonneg fun v _ => matrix_norm_nonneg _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => isi_100 (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have int_109 : ∑ v, isi_100 (x v) ≤ k * isi_100 (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (tower_constants_estimate hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, isi_100 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (mul_sub_le_of_abs_sub_le (m := k * lo η lam * ((1 + η) * lo η lam * √(det_scaled_evaluations_eq_smul η) ^ 2)) (matrix_norm_nonneg _)
    (filtration_bound_le_sum p (fin_three_cast_injective_1 _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ h_le_8020 int_109 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := real_parameter_bound_1 (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (det_scaled_evaluations_eq_smul η)) hη ((abs_nonneg _).trans hb) hβ h_le_8020 (int_109.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact scaled_pair_sum_bound_1 T hj ⟨by linarith, hα'⟩ hw0 hlo (uniformization_shear_3 hE _) (uniform_pair_iff.1 hE).2.1

end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
