module

public import P.OnePointFactorNeZero_M10330
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.GaloisRowUpdate_M42384

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

def integral_shear (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def projective_residue_vector (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (prime_field_alg_closure P) :=
  fun v => ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))

theorem cast_integral_shear (u : ℤ) : cast_int_matrix ℚ (integral_shear u) = gal_200 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [integral_shear, gal_200, cast_int_matrix, Matrix.map_apply]

theorem det_integral_shear (u : ℤ) : (integral_shear u).det = 1 := by
  simp [integral_shear, Matrix.det_fin_two]

theorem finite_projective_iterate_zero (P : Nat.Primes) (u : ℤ) :
    homogeneous_polynomial_of_coeffs (integral_shear u) (weighted_atlas_transform.field_range_le_of_ratios_generate (((u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))) = 0 := by
  simp [homogeneous_polynomial_of_coeffs, integral_shear, weighted_atlas_transform.field_range_le_of_ratios_generate]

theorem size_integral_shear_le (u : ℤ) : valued_linear_size (integral_shear u) ≤ 1 + u.natAbs := by
  unfold valued_linear_size
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [integral_shear]

theorem nat_abs_le_floor_exp {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem log_floor_exp_le (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def integral_unimodular_tuple_1 {A : DenseRationalPlaceSystem} {k : ℕ} (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 A.M k) (hg : ∀ v, D.g v = gal_200 (c v))
    (hfin : ∀ v, A.type_a_weight_parity_condition (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : DenseRationalPlaceSystem.IntegralUnimodularTuple A k where
  toData_1 := D
  exists_factorial_unit_threshold_of_std v := integral_shear (c v)
  cast v := by rw [hg v, cast_integral_shear]
  one v := det_integral_shear _
  fin := hfin
  H := H
  bound v := (size_integral_shear_le _).trans (hH v)

def extend_unimodular_tuple {A : DenseRationalPlaceSystem} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : weighted_atlas_transform.Data_1 A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = gal_200 (c v)) (hgl : D'.g (Fin.last k) = cast_int_matrix ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.type_a_weight_parity_condition (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (h_le_7456 : valued_linear_size g' ≤ H) : DenseRationalPlaceSystem.IntegralUnimodularTuple A (k + 1) where
  toData_1 := D'
  exists_factorial_unit_threshold_of_std := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => integral_shear (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, cast_integral_shear]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [det_integral_shear]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using h_le_7456
    · simpa using (size_integral_shear_le _).trans (hH v)

theorem height_sum_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {Y : ℝ} (hY : 100 ≤ Y)
    (h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (hle_101 : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * unimodular_tuple_degree d E ≤ Y ^ 80 := by
  unfold unimodular_tuple_degree
  have h_mem_1528 : 0 ≤ Y := by linarith
  have h_loc_21076 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have ten_101 : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have h_loc_24497 : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg h_mem_1528 5]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg h_mem_1528 80]
  · have h_le_1916 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hpos
    have h_le_7260 : (1 : ℝ) ≤ E.H := by exact_mod_cast hle_101
    have hL : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.arithmetic_compatibility_of_three_comparisons =    (2 * E.arithmetic_compatibility_of_three_comparisons) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.arithmetic_compatibility_of_three_comparisons by positivity)
      nlinarith
    have h_lt_325 : 0 ≤ Real.log (2 * E.H *    E.arithmetic_compatibility_of_three_comparisons) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ h_loc_21076  h_loc_4634 2) hL h_lt_325 (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul h_loc_4634 a3 a2 h_mem_1528
      nlinarith
    have h_le_6454 : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg h_mem_1528 4, pow_nonneg h_mem_1528 5]

open Classical in
theorem prime_le_weierstrass_height_bound (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : weighted_atlas_transform.Data_1 w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (h_loc_8753 : g'.det = 1) (h_arg_2878 : (valued_linear_size g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (prime_field_alg_closure P)) (hs' : ∀ P, homogeneous_polynomial_of_coeffs g' (weighted_atlas_transform.field_range_le_of_ratios_generate (s' P)) = 0)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (projective_residue_vector P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : weighted_atlas_transform.Data_1 w.A.M (k + 1)) (h_mem_12 : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (h_loc_5154 : ∀ v : Fin k, D'.z v.castSucc = D.z v) (h_loc_13804 : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = cast_int_matrix ℚ g') (h_loc_10868 : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.type_a_weight_parity_condition (D'.z (Fin.last k))) (h_loc_19869 : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (projective_residue_vector P c) (s' P)) ∧
      (∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V) ∧
      (∀ v, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
        dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_vector P c v) = w.A.map_105 P (D.z v)) →
        ∀ s, isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_vector P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (projective_residue_vector P c) (s' P) v) = w.A.map_105 P (D'.z v)) → ∀ s,
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (projective_residue_vector P c) (s' P))) z s) ^ 2
          ≤ isi_100 (D'.exi_107.exi_113 (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.degree_nonneg_of_rank_zero (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have hlo_118 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := residue_injective_outside_exception
    unfold indexed_polynomial_family_parameter_condition.hol_101 at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => nat_abs_le_floor_exp (exh_100 v)
  have h_le_7456 : valued_linear_size g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor h_arg_2878
  have h_loc_1423 : ∀ v : Fin k, D'.g v.castSucc = gal_200 (c v) := fun v => (h_mem_12 v).trans (hg v)
  have h_loc_13710 : ∀ v, w.A.type_a_weight_parity_condition (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [h_loc_5154 v]; exact hfin v
  let E := integral_unimodular_tuple_1 c D hg hfin _ hH
  let E' := extend_unimodular_tuple c g' D' h_loc_1423 hgl h_loc_8753 h_loc_13710 _ hH h_le_7456
  obtain ⟨height_linear_forms_le, -⟩ := vanishing_of_ratio_condition w.exists_bihomogeneous_coordinates ω E
  obtain ⟨-, h_loc_3218⟩ := vanishing_of_ratio_condition w.exists_bihomogeneous_coordinates ω E'
  obtain ⟨Y, h_loc_21456⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← h_loc_21456] at hΛ
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have valuation_condition_of_analytic_hypotheses : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [h_loc_21456]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul valuation_condition_of_analytic_hypotheses (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [h_loc_21456]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) valuation_condition_of_analytic_hypotheses
  have h_loc_13512 : 2 * unimodular_tuple_degree w.d E' / ω.Λ ≤ 1 / 4 := by
    have h_loc_4634 : (E'.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [h_loc_13804 v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg matrix_comparison_of_local_data hB, mul_nonneg matrix_comparison_of_local_data adj_101]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [h_loc_5154 v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg matrix_comparison_of_local_data hlo_118, mul_nonneg matrix_comparison_of_local_data adj_101]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.degree_nonneg_of_rank_zero (h_loc_13710 v)
    have hle_101 : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have h_le_1026 : Real.log E'.H ≤ Y ^ 2 := (log_floor_exp_le T).trans (pow_le_pow_left₀ adj_101 hTY 2)
    have h_loc_9582 := height_sum_estimate E' hY h_loc_4634 hD0 hDs hle_101 h_le_1026
    have h_le_3902 := ω.lambda_pos
    rw [div_le_iff₀ h_le_3902]
    linarith
  clear hΛ
  have szp_100 := ((residue_injective_outside_exception.eve_100 ω (ω.holds_outside_small_exception_finset Finset.univ (fun _ => ε) _ fun v _ => outside_exceptional_primes v)).eve_100 ω h_loc_3218).eve_100 ω
    (ω.holds_outside_small_exception_of_forall exists_residue_coordinates)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * unimodular_tuple_degree w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, h_arg_8653⟩, h_arg_11414⟩, h_arg_10002⟩ := szp_100.exists ω hsum
  have hnd : Function.Injective (projective_residue_vector P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hei_103 : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, h_arg_10002, fun v E hE => h_arg_8653 v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact height_linear_forms_le P (projective_residue_vector P c) hnd (fun v => finite_projective_iterate_zero P (c v)) z hz s (0, 1) hei_103
  · intro z hz s
    refine h_arg_11414 _ hinj (fun v => ?_) z hz s (0, 1) hei_103
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show homogeneous_polynomial_of_coeffs (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => integral_shear (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show homogeneous_polynomial_of_coeffs (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => integral_shear (c v)) g' v.castSucc) _ = 0
      simpa [projective_residue_vector] using finite_projective_iterate_zero P (c v)

end com_125
