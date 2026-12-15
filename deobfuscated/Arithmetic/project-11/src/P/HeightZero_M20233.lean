import P.ExistsHomogeneousExtension_M06486
import P.FgAdjoinAndIsTranscendenceBasis_M51743
import P.FgAdjoinAndIsTranscendenceBasis_M52566
import P.WittPolynomialWitness_M39600

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section

def local_polynomial_height {F : Type} [Field F] [NumberField F] (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : ℝ :=
  1 + bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam + Real.log |(discr F : ℝ)|

abbrev map_integral_polynomial {F : Type} [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (OrthogonalTripotentDecomposition F)[X] :=
  rational_matrix_algebra_extension_condition.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev witt_polynomial_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (OrthogonalTripotentDecomposition (padic_matrix_set_transform p))[X] :=
  (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff)

theorem witt_polynomial_map_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    witt_polynomial_map σ G = G.map (MvPolynomial.map (witt_constant_coeff.comp σ)) := by
  rw [witt_polynomial_map, Polynomial.map_map]
  congr 1
  ext <;> simp

def bivariate_eliminant {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem map_binary_transform :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (bivariate_eliminant G H) =
        bivariate_eliminant (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => ExplicitBounds_1.map_norm_adjoin_root_1 (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero : AbcStatement_1.ht (0 : F) = 0 := by
  simp [AbcStatement_1.ht]

theorem polynomial_height_nonneg_3 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP_1 P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

theorem bivariate_coefficient_height_nonneg (G : (OrthogonalTripotentDecomposition F)[X]) : 0 ≤ bivariate_coefficient_height G :=
  Finset.sum_nonneg fun _ _ => polynomial_height_nonneg_3 _

theorem polynomial_height_nonneg (f : F[X]) : 0 ≤ hU_1 f :=
  Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

end

theorem log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def coefficient_partial_derivative_1 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def bivariate_polynomial_transform_3 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * coefficient_partial_derivative_1 0 G + C (MvPolynomial.C β) * coefficient_partial_derivative_1 1 G +
    C lam * derivative G

private theorem coeff_pderiv_eq_pderiv_coeff (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (coefficient_partial_derivative_1 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [coefficient_partial_derivative_1, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem weighted_monic_coeff_eq_zero {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem nat_cast_add_one_eq_constant (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem coeff_directional_derivative_1 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (bivariate_polynomial_transform_3 G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [bivariate_polynomial_transform_3, coeff_add, coeff_C_mul, coeff_pderiv_eq_pderiv_coeff, coeff_derivative]

theorem map_specialized_polynomial {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (bivariate_polynomial_transform_3 G α β lam).map (MvPolynomial.map f) =
      bivariate_polynomial_transform_3 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, coeff_directional_derivative_1, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem coeff_transform_eq_zero_of_le {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (bivariate_polynomial_transform_3 G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [weighted_monic_coeff_eq_zero hG h, map_zero]
  simp [coeff_directional_derivative_1, hp, weighted_monic_coeff_eq_zero hG (Nat.lt_succ_of_le hi)]

theorem coeff_is_homogeneous_1 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (homogeneous_pred : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((bivariate_polynomial_transform_3 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have h_ne_zero_631 := hG.coeff_is_homogeneous i hi.le
    have hd := (homogeneous_pred.mul ((hG.coeff_is_homogeneous (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [coeff_directional_derivative_1, nat_cast_add_one_eq_constant]
    rw [h1] at h_ne_zero_631
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (homogeneous_pderiv h_ne_zero_631 k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [coeff_transform_eq_zero_of_le hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem singular_etale_chart_of_map {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic a N G) (φ : R →+* K) :
    CommonFormallyEtaleHypersurfaceChart a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.coeff_is_homogeneous i hi).map φ

theorem singular_etale_chart_map {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]}
    (hG : CommonFormallyEtaleHypersurfaceChart a N G) : CommonFormallyEtaleHypersurfaceChart a N (G.map (MvPolynomial.map f)) :=
  singular_etale_chart_of_map ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem singular_etale_chart_of_integral_map {a N : ℕ} {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedHomogeneousMonic
    a N rational_matrix_algebra_extension_condition) :
    CommonFormallyEtaleHypersurfaceChart a N (map_integral_polynomial rational_matrix_algebra_extension_condition) :=
  singular_etale_chart_of_map hG _

end

section

theorem weighted_monic_of_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : WeightedHomogeneousMonic a N (G.map (MvPolynomial.map f))) : WeightedHomogeneousMonic a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => homogeneous_of_map_homogeneous hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.coeff_is_homogeneous i hi

theorem coeff_total_degree_le_1 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.coeff_is_homogeneous i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [weighted_monic_coeff_eq_zero hG hi]

end

section
variable {R : Type} [CommRing R]

theorem support_degree_of_weighted_monic {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, support_exponents_add_eq_degree (hG.coeff_is_homogeneous i hi) hm⟩
  · simp [weighted_monic_coeff_eq_zero hG hi] at hm

theorem support_degree_le_product {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (support_degree_of_weighted_monic hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem coeff_derivative_cast {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, nat_cast_add_one_eq_constant]

theorem derivative_coeff_homogeneous {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative_cast]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.coeff_is_homogeneous (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [weighted_monic_coeff_eq_zero hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [coeff_derivative_cast, weighted_monic_coeff_eq_zero hG (Nat.lt_succ_of_le hi), mul_zero]

theorem coeff_pderiv_1 (i : Fin 2) (G : (OrthogonalTripotentDecomposition K)[X]) (n : ℕ) :
    (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  coeff_pderiv_eq_pderiv_coeff i G n

private theorem weighted_monic_of_singular_chart {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : WeightedHomogeneousMonic a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem resultant_derivative_homogeneous {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    (exists_residue_specialization G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  homogeneous_residue_specialization hG (derivative_coeff_homogeneous (weighted_monic_of_singular_chart hG)) fun i hi =>
    derivative_coeff_eq_zero (weighted_monic_of_singular_chart hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem specialized_resultant_homogeneous {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G)
    (ha : 1 ≤ a) {lam : OrthogonalTripotentDecomposition K} (homogeneous_pred : lam.IsHomogeneous (a - 1)) (α β : K) :
    (exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine homogeneous_residue_specialization hG
    (coeff_is_homogeneous_1 (weighted_monic_of_singular_chart hG) ha homogeneous_pred α β) fun i hi => ?_
  refine coeff_transform_eq_zero_of_le (weighted_monic_of_singular_chart hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem derivative_resultant_ne_zero_of_irreducible {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} {α β : K} {lam : OrthogonalTripotentDecomposition K}
    (hD : Data_1 a N G α β lam) : exists_residue_specialization G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have h_le_6503 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases h_loc_3015 : exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h_loc_3015]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(specialized_resultant_homogeneous hD.form ha hD.homogeneous_pred α β).totalDegree h_loc_3015] at h
    omega

theorem eval_weighted_scale {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have nonnegative_scale_3 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_binary_form_smul (hG.hom i nonnegative_scale_3), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def specialize_coefficients_2 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem polynomial_transform_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    specialize_coefficients_2 (G.map (MvPolynomial.map φ)) = (specialize_coefficients_2 G).map (mapRingHom
        φ) := by
  rw [specialize_coefficients_2, specialize_coefficients_2, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem bivariate_coeff_eq_support_sum (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    projective_coefficient (specialize_coefficients_2 G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [projective_coefficient, specialize_coefficients_2, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem coeff_degree_le_of_weighted_monic {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) (i : ℕ) : ((specialize_coefficients_2 G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := bivariate_coeff_eq_support_sum G i j
  rw [projective_coefficient] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (support_degree_of_weighted_monic hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem bidegree_of_weighted_monic {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedHomogeneousMonic a N G) : bidegree_le N (a * N) (specialize_coefficients_2 G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (coeff_degree_le_of_weighted_monic hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem exists_polynomial_ideal_witness {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    (Curves_1.atlas_endomorphism G).Monic ∧ (Curves_1.atlas_endomorphism G).natDegree = N ∧ bidegree_le N (a * N)
        (Curves_1.atlas_endomorphism G) ∧
      iterated_polynomial_condition_1 a (a * N : ℕ) (Curves_1.atlas_endomorphism G) := by
  have exists_weighted_homogeneous_monic_relation : (Curves_1.atlas_endomorphism G).natDegree = N :=
      by rw [Curves_1.atlas_endomorphism, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, exists_weighted_homogeneous_monic_relation, bidegree_of_weighted_monic (weighted_monic_of_singular_chart hG),
    fun i hi => ?_⟩
  have nonnegative_scale_3 : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (exists_weighted_homogeneous_monic_relation ▸ h))
  have h1 := coeff_degree_le_of_weighted_monic (weighted_monic_of_singular_chart hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
  have h3 : ((Curves_1.atlas_endomorphism G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem eval_reindexed_block {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (expand_to_five_variables G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [expand_to_five_variables, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem total_degree_reindexed_block_le {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedHomogeneousMonic a N G) : (expand_to_five_variables
        G).totalDegree ≤ a * N := by
  rw [expand_to_five_variables, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have nonnegative_scale_3 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.coeff_is_homogeneous i nonnegative_scale_3).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le nonnegative_scale_3
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end ExplicitBounds_1.Curves_1
