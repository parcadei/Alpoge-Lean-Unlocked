import P.WittPolynomialWitness_M39600

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

variable {K : Type} [Field K]

def polynomial_decomposition (d : ℕ) (c : K[X]) : w_arith.D.OrthogonalTripotentDecomposition K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem weight_one_fin_two_2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem sum_exponents_eq_degree {F : w_arith.D.OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← weight_one_fin_two_2]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem dehomogenize_monomial_1 (m : Fin 2 →₀ ℕ) (c : K) :
    tripotent_polynomial (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [tripotent_polynomial, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem dehomogenize_eq_sum (F : w_arith.D.OrthogonalTripotentDecomposition K) :
    tripotent_polynomial F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [tripotent_polynomial, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogenize_monomial_1 m _

private theorem tripotent_polynomial_mul (F F' : w_arith.D.OrthogonalTripotentDecomposition K) :
    tripotent_polynomial (F * F') = tripotent_polynomial F * tripotent_polynomial F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem polynomial_decomposition_is_homogeneous (d : ℕ) (c : K[X]) : (polynomial_decomposition d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (weight_one_fin_two_2 _).trans (by simp at hj ⊢; omega)

theorem dehomogenize_homogenize_1 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    tripotent_polynomial (polynomial_decomposition d c) = c := by
  rw [polynomial_decomposition, tripotent_polynomial, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (dehomogenize_monomial_1 _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem nat_degree_tripotent_polynomial_le_1 {F : w_arith.D.OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (tripotent_polynomial F).natDegree ≤ d := by
  rw [dehomogenize_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := sum_exponents_eq_degree hF hm
  omega

private theorem tripotent_polynomial_coeff {F : w_arith.D.OrthogonalTripotentDecomposition K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (tripotent_polynomial F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [dehomogenize_eq_sum, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := sum_exponents_eq_degree hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem tripotent_polynomial_nat_degree {F : w_arith.D.OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hei_103 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (tripotent_polynomial F).natDegree = d :=
  (nat_degree_tripotent_polynomial_le_1 hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [tripotent_polynomial_coeff hF]))

private def decomposition_fraction : FractionRing (w_arith.D.OrthogonalTripotentDecomposition K) :=
  algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0)

private def extend_derivation_1 : K[X] →+* FractionRing (w_arith.D.OrthogonalTripotentDecomposition K) :=
  eval₂RingHom ((algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K))).comp MvPolynomial.C)
    (algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K)) (MvPolynomial.X 1) / decomposition_fraction)

private theorem tensor_polynomial_factorization {F : w_arith.D.OrthogonalTripotentDecomposition K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K)) F =
      decomposition_fraction ^ d * extend_derivation_1 (tripotent_polynomial F) := by
  have hx : (decomposition_fraction : FractionRing (w_arith.D.OrthogonalTripotentDecomposition K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [dehomogenize_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← sum_exponents_eq_degree hF hm, pow_add]
  simp only [extend_derivation_1, decomposition_fraction, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem dehomogenize_injective_on_homogeneous {F F' : w_arith.D.OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : tripotent_polynomial F = tripotent_polynomial F') : F = F' :=
  IsFractionRing.injective (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K)) (by
    rw [tensor_polynomial_factorization hF, tensor_polynomial_factorization hF', h])

theorem homogenization_dvd_of_dehomogenization_dvd {D : w_arith.D.OrthogonalTripotentDecomposition K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ tripotent_polynomial D) :
    polynomial_decomposition h.natDegree h ∣ D := by
  by_cases h0 : tripotent_polynomial D = 0
  · rw [dehomogenize_injective_on_homogeneous hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, tripotent_polynomial, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have log_height_linear_family : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have exists_weighted_homogeneous_monic_relation : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul log_height_linear_family matrix_comparison_of_local_data, ← hk]; exact nat_degree_tripotent_polynomial_le_1 hD
  refine ⟨polynomial_decomposition (δ - h.natDegree) k, dehomogenize_injective_on_homogeneous hD ?_ ?_⟩
  · have := (polynomial_decomposition_is_homogeneous h.natDegree h).mul
      (polynomial_decomposition_is_homogeneous (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [tripotent_polynomial_mul, dehomogenize_homogenize_1 le_rfl,
      dehomogenize_homogenize_1 (by omega), hk]

theorem homogenization_total_degree {h : K[X]} (h0 : h ≠ 0) :
    (polynomial_decomposition h.natDegree h).totalDegree = h.natDegree :=
  (polynomial_decomposition_is_homogeneous _ _).totalDegree fun e => h0 (by
    rw [← dehomogenize_homogenize_1 (c := h) le_rfl, e, tripotent_polynomial, map_zero])

theorem optional_variable_coefficient_formula (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) (i : ℕ) :
    (atlas_endomorphism G).coeff i = tripotent_polynomial (G.coeff i) := by
  simp [atlas_endomorphism, tripotent_polynomial]

theorem chart_polynomial_monic {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]} (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) :
    (atlas_endomorphism G).Monic :=
  hG.monic.map _

theorem nat_degree_chart_polynomial_1 {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]} (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) :
    (atlas_endomorphism G).natDegree = N := by
  rw [atlas_endomorphism, hG.monic.natDegree_map, hG.deg]

private theorem scale_roots_atlas_map {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) :
    ((atlas_endomorphism G).map extend_derivation_1).scaleRoots (decomposition_fraction ^ a) =
      G.map (algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, optional_variable_coefficient_formula,
    (chart_polynomial_monic hG).natDegree_map, nat_degree_chart_polynomial_1 hG]
  by_cases hi : i ≤ N
  · rw [tensor_polynomial_factorization (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [tripotent_polynomial]

theorem irreducible_atlas_endomorphism {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]} (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G)
    (hi : Irreducible G) :
    Irreducible (atlas_endomorphism G) := by
  have h_loc_23611 : Irreducible (G.map (algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (chart_polynomial_monic hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← nat_degree_chart_polynomial_1 hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have height_bound_prod : G.map (algebraMap (w_arith.D.OrthogonalTripotentDecomposition K) (FractionRing (w_arith.D.OrthogonalTripotentDecomposition K))) =
      (f.map extend_derivation_1).scaleRoots (decomposition_fraction ^ a) *
        (g.map extend_derivation_1).scaleRoots (decomposition_fraction ^ a) := by
    rw [← scale_roots_atlas_map hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (h_loc_23611.isUnit_or_isUnit height_bound_prod).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map extend_derivation_1, ← natDegree_scaleRoots _ (decomposition_fraction ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map extend_derivation_1, ← natDegree_scaleRoots _ (decomposition_fraction ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end ExplicitBounds_1.Curves_1
