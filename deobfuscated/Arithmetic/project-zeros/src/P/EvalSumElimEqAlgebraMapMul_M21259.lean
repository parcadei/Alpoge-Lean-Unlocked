module
public import P.MapPolynomialFamilyComp_M57794
public import P.CoordinateLiftMulVec_M26214
public import P.ResidueCongrMul_M85138
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.ValuationBoundOfDerivationStability_M47497

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone

namespace IntegerPolynomial

variable {L : Type} [Field L] [NumberField L]

theorem arithmetic_point_neg (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem arithmetic_point_condition_one : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def witt_weight_bound (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem witt_weight_bound_1 : witt_weight_bound (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [arithmetic_point_condition_one]
  · simp [NumberField.house]

theorem witt_weight_bound_mul_linear {c H : ℝ} {F : (𝓞 L)[X]} (hF : witt_weight_bound c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    witt_weight_bound (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem row_polynomial_pow_mul_bound {c H : ℝ} {F : (𝓞 L)[X]} (hF : witt_weight_bound c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    witt_weight_bound ((2 * H) ^ n * c) (weighted_atlas_transform.matrix_row_polynomial g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := witt_weight_bound_mul_linear ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : weighted_atlas_transform.matrix_row_polynomial g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (weighted_atlas_transform.matrix_row_polynomial g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end IntegerPolynomial

namespace IntegerPolynomial

theorem sum_coeff_mul_eq_coeff_mul {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coeff_matrix_mul_coeff_matrix {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    weighted_atlas_transform.rectangular_polynomial_matrix Q n n * weighted_atlas_transform.rectangular_polynomial_matrix R n n = weighted_atlas_transform.rectangular_polynomial_matrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, weighted_atlas_transform.rectangular_polynomial_matrix]
  rw [sum_coeff_mul_eq_coeff_mul Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem exists_coefficient_matrix_right_inverse {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], weighted_atlas_transform.rectangular_polynomial_matrix Q n n * weighted_atlas_transform.rectangular_polynomial_matrix R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [coeff_matrix_mul_coeff_matrix]
  have one_sub_commutes_ad : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [weighted_atlas_transform.rectangular_polynomial_matrix, Matrix.one_apply]
  rw [one_sub_commutes_ad, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def eval_sum_elim_eq_algebra_map_mul (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem block_diagonal_mul_2 (f g : Fin k → Matrix (Fin m) (Fin m) L) : eval_sum_elim_eq_algebra_map_mul f * eval_sum_elim_eq_algebra_map_mul g = eval_sum_elim_eq_algebra_map_mul fun v => f v * g v := by
  ext p p'
  simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem block_det_one : eval_sum_elim_eq_algebra_map_mul (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end IntegerPolynomial

namespace IntegerPolynomial

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem inverse_eq_adjugate (E : h.IntegralUnimodularLifts k) (v : Fin k) : (E.exists_factorial_unit_threshold_of_std v)⁻¹ = (E.exists_factorial_unit_threshold_of_std v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem house_shear_entry_le (E : h.IntegralUnimodularLifts k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.exists_factorial_unit_threshold_of_std v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem house_inverse_entry_le (E : h.IntegralUnimodularLifts k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.exists_factorial_unit_threshold_of_std v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [inverse_eq_adjugate, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [arithmetic_point_neg, house_shear_entry_le]

theorem annihilator_product_weight_bound (E : h.IntegralUnimodularLifts k) (b : ℕ) (s : Finset (Fin k)) :
    witt_weight_bound ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, exists_monic_annihilator_of_commute E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using witt_weight_bound_1 (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := row_polynomial_pow_mul_bound ih (g := E.exists_factorial_unit_threshold_of_std a) (i := 0) (fun j => house_shear_entry_le E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem one_le_twice_height (E : h.IntegralUnimodularLifts k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem extension_coefficient_height_le (E : h.IntegralUnimodularLifts k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (antilinear_part_eq k b)) :
    NumberField.house (algebraMap (𝓞 L) L (transcendence_under_algebraic_extension E b p j)) ≤ (2 * (E.H : ℝ)) ^ antilinear_part_eq k b := by
  have h1 := row_polynomial_pow_mul_bound (witt_weight_bound_1 (L := L)) (g := (E.exists_factorial_unit_threshold_of_std p.1)⁻¹) (i := 1)
    (fun j => house_inverse_entry_le E p.1 1 j) (antilinear_part_eq k b - 1 - j)
  have h2 := row_polynomial_pow_mul_bound h1 (g := (E.exists_factorial_unit_threshold_of_std p.1)⁻¹) (i := 0) (fun j => house_inverse_entry_le E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (one_le_twice_height E) ?_)
  have := j.2; omega

theorem lie_realization_height_le (E : h.IntegralUnimodularLifts k) (b : ℕ) (r : Fin (antilinear_part_eq k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (exists_simple_lie_algebra_realization E b r p)) ≤ (2 * (E.H : ℝ)) ^ antilinear_part_eq k b := by
  have h0 := annihilator_product_weight_bound E b (Finset.univ.erase p.1)
  have h1 := row_polynomial_pow_mul_bound h0 (g := E.exists_factorial_unit_threshold_of_std p.1) (i := 1) (fun j => house_shear_entry_le E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := row_polynomial_pow_mul_bound h1 (g := E.exists_factorial_unit_threshold_of_std p.1) (i := 0) (fun j => house_shear_entry_le E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (one_le_twice_height E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold antilinear_part_eq; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem map_valuation_determinant (E : h.IntegralUnimodularLifts k) (b : ℕ) :
    (ValuationMatrixPolynomials.unimodular_block_matrix E b).map (algebraMap (𝓞 L) L) =
      eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix ((ValuationMatrixPolynomials.coordinate_lift_mul_vec E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [ValuationMatrixPolynomials.unimodular_block_matrix, eval_sum_elim_eq_algebra_map_mul, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [weighted_atlas_transform.rectangular_polynomial_matrix, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem coefficient_matrix_valuation (E : h.IntegralUnimodularLifts k) (b : ℕ) :
    (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) =
      eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix ((ValuationMatrixPolynomials.coordinate_lift_mul_vec E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, ValuationMatrixPolynomials.matrix_factorization, map_valuation_determinant]

theorem siegel_geometry_comparison (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    int_102.Sub.map (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) (siegel_geometry_of_analytic_data h z b) ≤ siegel_geometry_of_analytic_data h z b := by
  rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff]
  unfold siegel_geometry_of_analytic_data at hx ⊢
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx ⊢
  intro p
  rw [binary_map_apply_eq_sum]
  have e : (fun _ : Unit => ∑ p', (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact int_102.Sub.le_iff_pointwise.mp hle (hx p')
  · have h0 : (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, weighted_atlas_transform.rectangular_polynomial_matrix]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def map_sub_sum_zsmul (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (antilinear_part_eq k b) :=
  finProdFinEquiv.trans (finCongr (by unfold antilinear_part_eq; ring))

theorem lie_realization_matrix (E : h.IntegralUnimodularLifts k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, int_102.Sub.map D (siegel_geometry_of_analytic_data h z b) ≤ siegel_geometry_of_analytic_data h z b) ∧
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) * D * (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) = 1 := by
  choose R hR using fun v => exists_coefficient_matrix_right_inverse ((ValuationMatrixPolynomials.coordinate_lift_mul_vec E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ValuationMatrixPolynomials.coordinate_constant_coeff_ne_zero E b v))
    (2 * b)
  refine ⟨eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (R v) (2 * b) (2 * b), fun z => siegel_geometry_comparison z b R, ?_⟩
  have h1 : (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      ((toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) *
        eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, coefficient_matrix_valuation, block_diagonal_mul_2]
    simp only [hR]
    exact block_det_one
  exact (Matrix.mul_eq_one_comm_of_equiv (map_sub_sum_zsmul k b)).mp h1

theorem map_inv_of_det_eq_one (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem extension_matrix_apply (E : h.IntegralUnimodularLifts k) (b : ℕ) (x : Fin (antilinear_part_eq k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < antilinear_part_eq k b) :
    arithmeticAction_1 _ (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) x p = arithmeticAction_1 _ (weighted_atlas_transform.symmetric_power_matrix (E.g p.1)⁻¹ (antilinear_part_eq k b)) x ⟨p.2, hp⟩ := by
  rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, map_inv_of_det_eq_one _ (E.one p.1), ← weighted_atlas_transform.PolynomialMatrices_1.map_symmetric_power_matrix]
  rfl

end IntegerPolynomial

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)
variable {k : ℕ}

theorem extension_coefficient_norm_le (E : h.IntegralUnimodularLifts k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (antilinear_part_eq k b)) :
    NumberField.house ((transcendence_under_algebraic_extension E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ antilinear_part_eq k b := by
  simpa using IntegerPolynomial.extension_coefficient_height_le E b p j

theorem realization_height_bound (E : h.IntegralUnimodularLifts k) (b : ℕ) (r : Fin (antilinear_part_eq k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((exists_simple_lie_algebra_realization E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ antilinear_part_eq k b := by
  simpa using IntegerPolynomial.lie_realization_height_le E b r p

theorem coefficient_matrix_mul_vec_1 (E : h.IntegralUnimodularLifts k) (b : ℕ) : Function.Injective (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L).mulVec := by
  obtain ⟨D, -, h_arg_582⟩ := IntegerPolynomial.lie_realization_matrix E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, h_arg_582] using this

theorem map_siegel_subspace (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (b : ℕ) :
    recursive_weight_bound h E z b = int_102.Sub.map (toF (exists_simple_lie_algebra_realization E b)) (siegel_geometry_of_analytic_data h z b) := by
  obtain ⟨D, hD, h_arg_582⟩ := IntegerPolynomial.lie_realization_matrix E b
  apply le_antisymm
  · calc recursive_weight_bound h E z b = int_102.Sub.map ((toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) * D * (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L)) (recursive_weight_bound h E z b) := by
          rw [h_arg_582, int_102.Sub.map_one_1]
      _ = int_102.Sub.map (toF (exists_simple_lie_algebra_realization E b)) (int_102.Sub.map D (int_102.Sub.map (toF (transcendence_under_algebraic_extension E b)) (recursive_weight_bound h E z b))) := by
          simp only [int_102.Sub.ring_map_comp_compatible, Matrix.mul_assoc]
      _ ≤ int_102.Sub.map (toF (exists_simple_lie_algebra_realization E b)) (int_102.Sub.map D (siegel_geometry_of_analytic_data h z b)) :=
          int_102.Sub.map_monomial_1 _ (int_102.Sub.map_monomial_1 _ (int_102.Sub.map_le_iff_le_comap_2.mpr le_rfl))
      _ ≤ int_102.Sub.map (toF (exists_simple_lie_algebra_realization E b)) (siegel_geometry_of_analytic_data h z b) := int_102.Sub.map_monomial_1 _ (hD z)
  · rw [int_102.Sub.map_le_iff_le_comap_2]
    unfold recursive_weight_bound
    rw [int_102.Sub.matrix_pullback_comp, ← int_102.Sub.map_le_iff_le_comap_2, IntegerPolynomial.coefficient_matrix_valuation]
    exact IntegerPolynomial.siegel_geometry_comparison z b _

theorem recursive_filtration_eq_iinf (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) b) :
    recursive_weight_bound h E z b = ⨅ v, unimodular_lift_subspace E z v b (antilinear_part_eq k b) := by
  have hnd : ∀ v, unimodular_lift_subspace E z v b (antilinear_part_eq k b) = int_102.Sub.exi_108 (weighted_atlas_transform.symmetric_power_matrix (E.g v)⁻¹ (antilinear_part_eq k b))
      (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin (antilinear_part_eq k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold unimodular_lift_subspace
    rw [weighted_atlas_transform.PolynomialMatrix_10.map_symmetric_power_eq_inverse_image (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (antilinear_part_eq k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, int_102.Sub.le_iff_pointwise]
    intro x hx
    unfold recursive_weight_bound siegel_geometry_of_analytic_data at hx
    rw [int_102.Sub.mem_matrix_preimage_iff, weighted_atlas_transform.mem_coordinate_product_iff] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [IntegerPolynomial.extension_matrix_apply E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), int_102.Sub.top_carrier]
      exact Submodule.mem_top
  · rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    have wed_100 : ∀ v, x ∈ (unimodular_lift_subspace E z v b (antilinear_part_eq k b)).1 := fun v => int_102.Sub.le_iff_pointwise.mp (iInf_le _ v) hx
    unfold recursive_weight_bound siegel_geometry_of_analytic_data
    rw [int_102.Sub.mem_matrix_preimage_iff, weighted_atlas_transform.mem_coordinate_product_iff]
    intro p
    have hp : (p.2 : ℕ) < antilinear_part_eq k b := by
      have := p.2.2; have := p.1.2; unfold antilinear_part_eq; nlinarith
    have h3 := wed_100 p.1
    rw [hnd, int_102.Sub.mem_matrix_preimage_iff, weighted_atlas_transform.mem_coordinate_product_iff] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [IntegerPolynomial.extension_matrix_apply E b x p hp]
    simpa using h4

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
