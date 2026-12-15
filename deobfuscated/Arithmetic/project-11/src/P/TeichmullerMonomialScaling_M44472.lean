import P.MatrixWittCoordinates_M78864
import P.TruncateWittMapEval_M94782
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M31110
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def weighted_exponent (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => s v.1.1 * p ^ v.1.2) a

abbrev bounded_poly_atlas (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (Pol_101 K fun _ : Fin N => m + 1)

abbrev bounded_atlas_polynomial_family (K : Type) [Field K] (m N : ℕ) : Type := Pol_101 (bounded_poly_atlas K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def bounded_witt_lift (m N : ℕ) (j : Fin N) : WittCoordinateLift p (Fin N) (bounded_poly_atlas K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : bounded_poly_atlas K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    WittCoordinateLift.map ((Polynomial.CAlgHom : (Pol_101 K fun _ : Fin N => m + 1) →ₐ[K] bounded_poly_atlas K m N) :
      (Pol_101 K fun _ : Fin N => m + 1) →+* bounded_poly_atlas K m N) (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K) l

theorem teichmuller_monomial_scaling {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : WittCoordinateLift p ι B) (a : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ weighted_exponent p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [weighted_exponent]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : Pol_101 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : weighted_exponent p s (a + b) = weighted_exponent p s a + weighted_exponent p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, ev_variable]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, MultivariatePolynomial_2.teichmuller_mul_coeff_2]
    simp only [weighted_exponent, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem monomial_fixed_by_truncation {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : Mat_100
    dep) :
    ev K dep (exists_universal_support_polynomial p dep B) (monomial a 1 : Pol_101 K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : Pol_101 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : Pol_101 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, ev_variable, MultivariatePolynomialTheory.support_polynomial_top_coeff]

theorem weighted_exponent_cast_eq {ι : Type} {m : ℕ} (s : ι → ℕ) (a : Mat_100 fun _ : ι => m + 1) :
    (weighted_exponent p s a : ℝ) = finrank_adjoin_le_card_of_galois_labels p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [weighted_exponent, finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb =>
    have h1 : weighted_exponent p s (a + b) = weighted_exponent p s a + weighted_exponent p s b := map_add _ _ _
    have h2 : finrank_adjoin_le_card_of_galois_labels p (fun l => (s l : ℝ)) (a + b) = finrank_adjoin_le_card_of_galois_labels p (fun l => (s l : ℝ)) a + finrank_adjoin_le_card_of_galois_labels p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [weighted_exponent, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, exists_monic_division_degree_bound]
    push_cast
    field_simp
    ring

theorem eval_witt_polynomial_2 {m N : ℕ} (j : Fin N) (b : Mat_100 fun _ : Fin N => m + 1) (r : K) :
    ev K _ (bounded_witt_lift (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ weighted_exponent p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : Pol_101 K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (bounded_witt_lift (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ weighted_exponent p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (WittCoordinateLift.map ((Polynomial.CAlgHom : (Pol_101 K fun _ : Fin N => m + 1) →ₐ[K] bounded_poly_atlas K m N) :
          (Pol_101 K fun _ : Fin N => m + 1) →+* bounded_poly_atlas K m N) (exists_universal_support_polynomial p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    teichmuller_monomial_scaling _ _ _ _
  have h3 : ev K _ (bounded_witt_lift (p := p) (K := K) m N j) (C r) = algebraMap K (bounded_poly_atlas K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← map_coordinate_eval, eval_elimination_coordinate, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem coeff_eval_witt_polynomial {m N : ℕ} (j : Fin N) (R : Pol_101 K fun _ : Fin N => m + 1)
    (a : Mat_100 fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (bounded_witt_lift (p := p) (K := K) m N j) R)
      (weighted_exponent p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [eval_witt_polynomial_2, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem polynomial_degree_condition_holds_14 : witt_matrix_weight_bound_after_derivation := by
  intro p _ K _ _ N m ChainMatrixConditions P δ c dif_105 hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j} := by
    funext l
    simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : bounded_poly_atlas K m N →ₐ[K] bounded_atlas_polynomial_family K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have h_loc_10127 : ∀ b, ι₂ b = C b := fun b => rfl
  set eigenspace_inf_finrank_bound : bounded_atlas_polynomial_family K m N := C Polynomial.X with h_mem_58
  set τ : WittVector p (bounded_atlas_polynomial_family K m N) := WittVector.teichmuller p eigenspace_inf_finrank_bound with hτ
  set h_loc_6950 : WittCoordinateLift p (Fin N) (bounded_atlas_polynomial_family K m N) :=
    WittCoordinateLift.map (ι₂ : bounded_poly_atlas K m N →+* bounded_atlas_polynomial_family K m N) (bounded_witt_lift (p := p) (K := K) m N
        j) with hxE
  set FilteredCoefficientConditions : Matrix (Fin N) (Fin N) (WittVector p (bounded_atlas_polynomial_family K m N)) :=
    ChainMatrixConditions.map (WittVector.map (algebraMap K (bounded_atlas_polynomial_family K m N))) with mem_of_coeff_mem
  set ε : WittCoordinateLift p (Fin N) (bounded_atlas_polynomial_family K m N) := exists_universal_support_polynomial p (fun _ : Fin N => m + 1) (bounded_poly_atlas K m N) with hε
  set ε' : Fin N → WittVector p (bounded_atlas_polynomial_family K m N) := Matrix.mulVec FilteredCoefficientConditions⁻¹ ε with hε'
  set η : WittCoordinateLift p (Fin N) (bounded_atlas_polynomial_family K m N) := fun l => τ * ε l with hη
  set h_le_963 : WittCoordinateLift p (Fin N) (bounded_atlas_polynomial_family K m N) :=
    WittCoordinateLift.map (ev K (fun _ : Fin N => m + 1) h_loc_6950 : (Pol_101 K fun _ : Fin N => m + 1) →+* bounded_atlas_polynomial_family K m N)
      (matrix_witt_coordinates p K m N ChainMatrixConditions) with h_loc_8389
  set V : WittCoordinateLift p (Fin N) (bounded_atlas_polynomial_family K m N) := fun l =>
    WittVector.map (ι₂ : bounded_poly_atlas K m N →+* bounded_atlas_polynomial_family K m N)
        (WittCoordinateLift.map ((Polynomial.CAlgHom : (Pol_101 K fun _ : Fin N => m + 1) →ₐ[K] bounded_poly_atlas K m N) :
          (Pol_101 K fun _ : Fin N => m + 1) →+* bounded_poly_atlas K m N) (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : WittCoordinateLift p (Fin N) (bounded_atlas_polynomial_family K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = h_loc_6950 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, WittCoordinateLift.map, bounded_witt_lift, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, h_loc_10127, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit FilteredCoefficientConditions.det := by
    have h : FilteredCoefficientConditions.det = WittVector.map (algebraMap K (bounded_atlas_polynomial_family K m
        N)) ChainMatrixConditions.det := (RingHom.map_det _ ChainMatrixConditions).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ dif_105).map _
  have hinv : ∀ i, ∑ j', FilteredCoefficientConditions i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec FilteredCoefficientConditions ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, WittVector.truncate (m + 1)
      (WittCoordinateLift.map (ev K (fun _ : Fin N => m + 1) W : (Pol_101 K fun _ : Fin N => m + 1) →+* bounded_atlas_polynomial_family K m N)
        (matrix_witt_coordinates p K m N ChainMatrixConditions) i) = WittVector.truncate (m + 1) ((h_le_963 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, h_loc_8389, truncate_witt_map_eval, truncate_witt_map_eval, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [mem_of_coeff_mem, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) P) = ev K (fun _ : Fin N => m + 1) (h_le_963 +
      η) P := by
    rw [map_coordinate_eval]
    exact DFunLike.congr_fun (ev_eq_of_truncate_eq exists_ad_nilpotent_eigenvector_of_row_pairings) P
  have h_le_3994 : ev K _ W (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) P) ∈ Ideal.span {eigenspace_inf_finrank_bound ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N ChainMatrixConditions) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ weighted_exponent p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) a := by
        have h := hP j
        rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := weighted_exponent_cast_eq (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have h_analytic_53 : ev K _ W (monomial a 1) = eigenspace_inf_finrank_bound ^ weighted_exponent p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      teichmuller_monomial_scaling eigenspace_inf_finrank_bound _ V a
    rw [show (monomial a (Q.coeff a) : Pol_101 K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, h_analytic_53, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have h_loc_5629 : ∀ J, ev K (fun _ : Fin N => m + 1) h_le_963 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (bounded_witt_lift (p := p) (K := K) m N j) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p
          K J P)) *
        Polynomial.X ^ weighted_exponent p (fun _ : Fin N => 1) J) := by
    intro J
    have h_le_3447 : ev K _ η (monomial J 1) = eigenspace_inf_finrank_bound ^ weighted_exponent p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := teichmuller_monomial_scaling (p := p) (K := K) eigenspace_inf_finrank_bound (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [h_loc_8389, ← map_coordinate_eval, hxE, ← map_coordinate_eval, h_le_3447, hε, monomial_fixed_by_truncation, h_loc_10127, h_mem_58, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have h_loc_16179 : (ev K (fun _ : Fin N => m + 1) (h_le_963 + η) P).coeff I =
      ev K _ (bounded_witt_lift (p := p) (K := K) m N j) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K I P)) *
        Polynomial.X ^ weighted_exponent p (fun _ : Fin N => 1) I := by
    rw [exists_eval_sub_eq_sum h_le_963 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_loc_5629, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, h_loc_19712⟩ := Ideal.mem_span_singleton.1 (hG ▸ h_le_3994)
  have h_loc_10576 : ev K _ (bounded_witt_lift (p := p) (K := K) m N j) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K
      I P)) *
      Polynomial.X ^ weighted_exponent p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← h_loc_16179, h_loc_19712, h_mem_58, ← C_pow, coeff_C_mul]
  rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have valuation_condition_of_analytic_hypotheses : k ≤ weighted_exponent p (Pi.single j 1 : Fin N → ℕ) a + weighted_exponent p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (weighted_exponent p (Pi.single j 1 : Fin N → ℕ) a + weighted_exponent p (fun _ : Fin N => 1) I)) h_loc_10576
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← coeff_eval_witt_polynomial (p := p) j, h]
    simp
  have h3 := weighted_exponent_cast_eq (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := weighted_exponent_cast_eq (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have abv_100 : (k : ℝ) ≤ (finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) a + finrank_adjoin_le_card_of_galois_labels p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 valuation_condition_of_analytic_hypotheses
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) a + finrank_adjoin_le_card_of_galois_labels p 1 I := le_of_mul_le_mul_right (h5.trans abv_100) hp
  change δ - c ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) a
  linarith

end ExplicitBounds_1.EffectiveSubspace_1
