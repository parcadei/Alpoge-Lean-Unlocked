module
public import P.MapPolynomialFamilyComp_M57794
public import P.ResidueCongrMul_M85138

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.ValuationMatrixPolynomials

open Ari_102 com_125 com_125.Field ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
open Ari_102.weighted_atlas_transform.PolynomialMatrices_1 (val generating_point_specialization residue_congr_mul val_row_polynomial_pow row_polynomial_mul matrix_row_polynomial_map nat_degree_row_pow_le)

section Subst

variable {A : Type} [CommRing A]

theorem homogeneous_eval_prod {ι : Type} (s : Finset ι) (p : A × A) (f : ι → A[X]) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    val p (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, val p (n i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [generating_point_specialization]
  | @insert a s ha ih =>
    have h_mem_588 : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      residue_congr_mul p (hf a (Finset.mem_insert_self a s)) h_mem_588,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem homogeneous_eval_eq_sum_coeff {e : ℕ} (he : 0 < e) (F : A[X]) (a c : A[X]) :
    ∑ j : Fin e, C (F.coeff j) * (a ^ (j : ℕ) * c ^ (e - 1 - j)) = val (a, c) (e - 1) (F.map C) := by
  rw [generating_point_specialization]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem row_polynomial_pow_transform (γ g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val (weighted_atlas_transform.matrix_row_polynomial γ 0, weighted_atlas_transform.matrix_row_polynomial γ 1) n ((weighted_atlas_transform.matrix_row_polynomial g i ^ n).map C) = weighted_atlas_transform.matrix_row_polynomial (g * γ) i ^ n := by
  rw [Polynomial.map_pow, matrix_row_polynomial_map, val_row_polynomial_pow, row_polynomial_mul]
  simp [Matrix.map_apply]

end Subst

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

def coordinate_lift_mul_vec (E : h.IntegralUnimodularLifts k) (b : ℕ) (v : Fin k) : (𝓞 L)[X] :=
  ∏ w ∈ Finset.univ.erase v, weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 ^ (2 * b)

def unimodular_block_matrix (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  Matrix.of fun p p' => if p.1 = p'.1 then weighted_atlas_transform.rectangular_polynomial_matrix (coordinate_lift_mul_vec E b p.1) (2 * b) (2 * b) p.2 p'.2 else 0

theorem local_factor_mul_inv (E : h.IntegralUnimodularLifts k) (v : Fin k) : E.exists_factorial_unit_threshold_of_std v * (E.exists_factorial_unit_threshold_of_std v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [E.one v]; exact isUnit_one)

theorem matrix_factorization (E : h.IntegralUnimodularLifts k) (b : ℕ) : transcendence_under_algebraic_extension E b * exists_simple_lie_algebra_realization E b = unimodular_block_matrix E b := by
  refine Matrix.ext fun p p' => ?_
  obtain ⟨v, i⟩ := p
  obtain ⟨v', i'⟩ := p'
  have hb : 0 < b := by have := i.2; omega
  have hk : 0 < k := Fin.pos v
  have he : 0 < antilinear_part_eq k b := by unfold antilinear_part_eq; positivity
  have hsum : (transcendence_under_algebraic_extension E b * exists_simple_lie_algebra_realization E b) (v, i) (v', i') =
      (∑ j : Fin (antilinear_part_eq k b), C ((exists_monic_annihilator_of_commute E v' ^ (i' : ℕ) * lift_polynomial E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', exists_monic_annihilator_of_commute E w ^ (2 * b)).coeff j) *
        (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v)⁻¹ 0 ^ (j : ℕ) * weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v)⁻¹ 1 ^ (antilinear_part_eq k b - 1 - j))).coeff i := by
    simp only [Matrix.mul_apply, transcendence_under_algebraic_extension, exists_simple_lie_algebra_realization, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have exists_weighted_homogeneous_monic_relation : antilinear_part_eq k b - 1 = ((i' : ℕ) + (2 * b - 1 - i')) + ∑ w ∈ Finset.univ.erase v', 2 * b := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    unfold antilinear_part_eq
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi := i'.2
    have h2 : 2 * (k' + 1) * b = (k' + 1 - 1) * (2 * b) + 2 * b := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h2]
    generalize (k' + 1 - 1) * (2 * b) = M
    omega
  have is_unit_of_matrix_base_change : (exists_monic_annihilator_of_commute E v' ^ (i' : ℕ) * lift_polynomial E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', exists_monic_annihilator_of_commute E w ^ (2 * b)).map C =
      ((weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v') 0 ^ (i' : ℕ)).map C * (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v') 1 ^ (2 * b - 1 - i')).map C) *
        ∏ w ∈ Finset.univ.erase v', (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w) 0 ^ (2 * b)).map C := by
    simp only [exists_monic_annihilator_of_commute, lift_polynomial, Polynomial.map_mul, Polynomial.map_prod]
  have exists_normalized_moment_derivative : ((weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v') 0 ^ (i' : ℕ)).map C).natDegree ≤ i' :=
    Polynomial.natDegree_map_le.trans (nat_degree_row_pow_le _ _ _)
  have has_deriv_at_linear_mul_difference : ((weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ 2 * b - 1 - i' :=
    Polynomial.natDegree_map_le.trans (nat_degree_row_pow_le _ _ _)
  have hlo_173 : ∀ w ∈ Finset.univ.erase v', ((weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w) 0 ^ (2 * b)).map C).natDegree ≤ 2 * b :=
    fun w _ => Polynomial.natDegree_map_le.trans (nat_degree_row_pow_le _ _ _)
  have h_ne_92 : ((weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v') 0 ^ (i' : ℕ)).map C *
      (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ (i' : ℕ) + (2 * b - 1 - i') :=
    Polynomial.natDegree_mul_le.trans (add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference)
  have h_loc_19758 : (∏ w ∈ Finset.univ.erase v', (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w) 0 ^ (2 * b)).map C).natDegree ≤
      ∑ w ∈ Finset.univ.erase v', 2 * b :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum hlo_173)
  have com_102 := homogeneous_eval_eq_sum_coeff he (exists_monic_annihilator_of_commute E v' ^ (i' : ℕ) * lift_polynomial E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', exists_monic_annihilator_of_commute E w ^ (2 * b)) (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v)⁻¹ 0) (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v)⁻¹ 1)
  have h_loc_9067 : val (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v)⁻¹ 0, weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v)⁻¹ 1) (antilinear_part_eq k b - 1)
      ((exists_monic_annihilator_of_commute E v' ^ (i' : ℕ) * lift_polynomial E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', exists_monic_annihilator_of_commute E w ^ (2 * b)).map C) =
      weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v' * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 ^ (i' : ℕ) * weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v' * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 1 ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 ^ (2 * b) := by
    rw [is_unit_of_matrix_base_change, exists_weighted_homogeneous_monic_relation, residue_congr_mul _ h_ne_92 h_loc_19758, residue_congr_mul _ exists_normalized_moment_derivative has_deriv_at_linear_mul_difference, homogeneous_eval_prod _ _ _ _ hlo_173]
    simp only [row_polynomial_pow_transform]
  rw [hsum, com_102, h_loc_9067]
  have hX : weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 = X := by
    rw [local_factor_mul_inv]; simp [weighted_atlas_transform.matrix_row_polynomial]
  by_cases wed_100 : v = v'
  · subst wed_100
    have h1 : weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 1 = 1 := by
      rw [local_factor_mul_inv]; simp [weighted_atlas_transform.matrix_row_polynomial]
    rw [hX, h1, one_pow, mul_one]
    simp only [unimodular_block_matrix, Matrix.of_apply, if_true, weighted_atlas_transform.rectangular_polynomial_matrix, coordinate_lift_mul_vec]
    rw [mul_comm]
  · have hmem : v ∈ Finset.univ.erase v' := Finset.mem_erase.mpr ⟨wed_100, Finset.mem_univ _⟩
    have hdvd : (X : (𝓞 L)[X]) ^ (2 * b) ∣ ∏ w ∈ Finset.univ.erase v',
        weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 ^ (2 * b) := by
      have := Finset.dvd_prod_of_mem (fun w => weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std w * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 ^ (2 * b)) hmem
      simpa only [hX] using this
    have h0 := Polynomial.X_pow_dvd_iff.mp (Dvd.dvd.mul_left hdvd
      (weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v' * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 ^ (i' : ℕ) * weighted_atlas_transform.matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v' * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 1 ^ (2 * b - 1 - i')))
      i i.2
    rw [h0]
    simp [unimodular_block_matrix, wed_100]

theorem matrix_minor_expansion (E : h.IntegralUnimodularLifts k) (v w : Fin k) :
    (E.exists_factorial_unit_threshold_of_std w * (E.exists_factorial_unit_threshold_of_std v)⁻¹) 0 1 = E.exists_factorial_unit_threshold_of_std w 0 1 * E.exists_factorial_unit_threshold_of_std v 0 0 - E.exists_factorial_unit_threshold_of_std w 0 0 * E.exists_factorial_unit_threshold_of_std v 0 1 := by
  rw [Matrix.inv_def, E.one v, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp
  ring

theorem coordinate_constant_coeff_ne_zero (E : h.IntegralUnimodularLifts k) (b : ℕ) (v : Fin k) : (coordinate_lift_mul_vec E b v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, coordinate_lift_mul_vec, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow]
  refine pow_ne_zero _ ?_
  have hw' : w ≠ v := Finset.ne_of_mem_erase hw
  have hc : ∀ u i j, E.g u i j = ((E.exists_factorial_unit_threshold_of_std u i j : 𝓞 L) : L) := fun u i j => by rw [E.cast u]; rfl
  simp only [weighted_atlas_transform.matrix_row_polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  rw [matrix_minor_expansion]
  intro h0
  apply E.exists_uniform_weight_relation hw'
  rw [hc, hc, hc, hc]
  exact_mod_cast (show E.exists_factorial_unit_threshold_of_std w 0 0 * E.exists_factorial_unit_threshold_of_std v 0 1 = E.exists_factorial_unit_threshold_of_std w 0 1 * E.exists_factorial_unit_threshold_of_std v 0 0 by linear_combination -h0)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.ValuationMatrixPolynomials
