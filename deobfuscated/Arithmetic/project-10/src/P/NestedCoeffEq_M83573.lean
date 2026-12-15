import P.TripleSubOneMulEqZero_M98518

noncomputable section
namespace w_arith.D
open Polynomial

variable {K : Type} [Field K]

def induced_element_map (d : ℕ) (c : K[X]) : OrthogonalTripotentDecomposition K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem weight_one_fin_two_2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem degree_fin_pair (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact weight_one_fin_two_2 m

theorem binary_support_exponents_sum {F : OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← weight_one_fin_two_2]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem dehomogenize_monomial_2 (m : Fin 2 →₀ ℕ) (c : K) : tripotent_polynomial_2 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [tripotent_polynomial_2, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem univariate_projection_eq_sum_support (F : OrthogonalTripotentDecomposition K) : tripotent_polynomial_2 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [tripotent_polynomial_2, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogenize_monomial_2 m _

theorem dehomogenization_mul (F F' : OrthogonalTripotentDecomposition K) : tripotent_polynomial_2 (F * F') = tripotent_polynomial_2 F * tripotent_polynomial_2 F' := map_mul _ _ _

theorem induced_element_map_is_homogeneous (d : ℕ) (c : K[X]) : (induced_element_map d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [degree_fin_pair]; simp at hj ⊢; omega

theorem dehomogenize_homogenize_2 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : tripotent_polynomial_2 (induced_element_map d c) = c := by
  have e : tripotent_polynomial_2 (induced_element_map d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [induced_element_map, tripotent_polynomial_2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change tripotent_polynomial_2 _ = _
    rw [dehomogenize_monomial_2]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem nat_degree_tripotent_polynomial_le {F : OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) : (tripotent_polynomial_2 F).natDegree ≤ d := by
  rw [univariate_projection_eq_sum_support]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := binary_support_exponents_sum hF hm; omega

theorem coeff_dehomogenization_eq_eval {F : OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (tripotent_polynomial_2 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [univariate_projection_eq_sum_support, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := binary_support_exponents_sum hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem nat_degree_of_nonzero_at_infinity {F : OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) (hei_103 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (tripotent_polynomial_2 F).natDegree = d :=
  le_antisymm (nat_degree_tripotent_polynomial_le hF) (le_natDegree_of_ne_zero (by rwa [coeff_dehomogenization_eq_eval hF]))

def right_tensor_fraction_embedding : K[X] →+* FractionRing (OrthogonalTripotentDecomposition K) :=
  eval₂RingHom ((algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K))).comp MvPolynomial.C)
    (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 1) /
      algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0))

theorem first_variable_ne_zero_in_fraction_field : algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem tensor_polynomial_factorization {F : OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) F =
      algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0) ^ d * right_tensor_fraction_embedding (tripotent_polynomial_2 F) := by
  have hx := (first_variable_ne_zero_in_fraction_field : algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [univariate_projection_eq_sum_support, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := binary_support_exponents_sum hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [right_tensor_fraction_embedding, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem homogeneous_ext_dehomogenize {F F' : OrthogonalTripotentDecomposition K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : tripotent_polynomial_2 F = tripotent_polynomial_2 F') : F = F' :=
  IsFractionRing.injective (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (by
    rw [tensor_polynomial_factorization hF, tensor_polynomial_factorization hF', h])

theorem homogenize_dvd_of_dehomogenize_dvd {D : OrthogonalTripotentDecomposition K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ tripotent_polynomial_2 D) :
    induced_element_map h.natDegree h ∣ D := by
  by_cases h0 : tripotent_polynomial_2 D = 0
  · have : D = 0 := homogeneous_ext_dehomogenize hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [tripotent_polynomial_2])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have log_height_linear_family : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have exists_weighted_homogeneous_monic_relation : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul log_height_linear_family matrix_comparison_of_local_data, ← hk]; exact nat_degree_tripotent_polynomial_le hD
  refine ⟨induced_element_map (δ - h.natDegree) k, homogeneous_ext_dehomogenize hD ?_ ?_⟩
  · have := (induced_element_map_is_homogeneous h.natDegree h).mul (induced_element_map_is_homogeneous (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [dehomogenization_mul, dehomogenize_homogenize_2 le_rfl, dehomogenize_homogenize_2 (by omega), hk]

theorem total_degree_homogenize {h : K[X]} (h0 : h ≠ 0) : (induced_element_map h.natDegree h).totalDegree = h.natDegree :=
  (induced_element_map_is_homogeneous _ _).totalDegree fun e => h0 (by
    have := dehomogenize_homogenize_2 (c := h) le_rfl; rw [e] at this; rw [← this]; simp [tripotent_polynomial_2])

theorem nested_coeff_eq (G : (OrthogonalTripotentDecomposition K)[X]) (i : ℕ) : (dehomogenize_ne_zero_of_is_homogeneous G).coeff i = tripotent_polynomial_2 (G.coeff i) := by
  simp [dehomogenize_ne_zero_of_is_homogeneous, tripotent_polynomial_2]

theorem dehomogenize_monic {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : (dehomogenize_ne_zero_of_is_homogeneous G).Monic := hG.monic.map _

theorem degree_dehomogenize {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : (dehomogenize_ne_zero_of_is_homogeneous G).natDegree = N := by
  rw [dehomogenize_ne_zero_of_is_homogeneous, hG.monic.natDegree_map, hG.deg]

theorem etale_chart_fraction_field_relation {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    ((dehomogenize_ne_zero_of_is_homogeneous G).map right_tensor_fraction_embedding).scaleRoots (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, nested_coeff_eq, (dehomogenize_monic hG).natDegree_map, degree_dehomogenize hG]
  by_cases hi : i ≤ N
  · rw [tensor_polynomial_factorization (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [tripotent_polynomial_2]

theorem irreducible_dehomogenization {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (hi : Irreducible G) :
    Irreducible (dehomogenize_ne_zero_of_is_homogeneous G) := by
  have h_loc_23611 : Irreducible (G.map (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((dehomogenize_monic hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := degree_dehomogenize hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have height_bound_prod : G.map (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K))) =
      (f.map right_tensor_fraction_embedding).scaleRoots (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0) ^ a) *
        (g.map right_tensor_fraction_embedding).scaleRoots (algebraMap (OrthogonalTripotentDecomposition K) (FractionRing (OrthogonalTripotentDecomposition K)) (MvPolynomial.X 0) ^ a) := by
    rw [← etale_chart_fraction_field_relation hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map right_tensor_fraction_embedding).leadingCoeff, (hg.map right_tensor_fraction_embedding).leadingCoeff, mul_one]; exact one_ne_zero
  rcases h_loc_23611.isUnit_or_isUnit height_bound_prod with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end w_arith.D
