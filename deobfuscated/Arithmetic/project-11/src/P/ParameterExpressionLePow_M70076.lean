import P.PolynomialSizeNonneg_M66903
import P.NatDegreeMonicRemainder_M53384
import P.FgAdjoinAndIsTranscendenceBasis_M09220
import P.UniformBoundOfParameterBounds_M01971
import P.EvalCharpolyLeftMul_M63063
import P.LogHouseQuotientLe_M85033
import P.ExistsPolynomialGlCurveOfNilpotent_M01614
import P.RootHeightLe_M00305

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K]

private def projective_coefficient_polynomial {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((monic_remainder M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def projective_image_polynomial {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion K δ Λ) (A : (𝓞 K)[X][X]) (m n : ℕ) : (OrthogonalTripotentDecomposition K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (selected_monomial_transform (2 * δ * m * (M.g.natDegree - j)) (projective_coefficient_polynomial M A n j))

section analytic_image_condition_3
variable {δ m n : ℕ} {Λ L : ℝ} (M : ProjectiveImageCriterion K δ Λ) (A : (𝓞 K)[X][X])

private theorem projective_coefficient_transform (i : ℕ) :
    (projective_image_polynomial M A m n).coeff i = if i ≤ M.g.natDegree then
      selected_monomial_transform (2 * δ * m * (M.g.natDegree - i)) (projective_coefficient_polynomial M A n i) else 0 := by
  simp [projective_image_polynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem projective_coefficient_top : projective_coefficient_polynomial M A n M.g.natDegree = 1 := by
  have h := (monic_remainder_monic M.g A M.monic).coeff_natDegree
  rw [nat_degree_monic_remainder] at h
  simp [projective_coefficient_polynomial, h]

private theorem nat_degree_projective_coeff_le (hA : Sized_1 A m L) (j : ℕ) :
    (projective_coefficient_polynomial M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (nat_degree_remainder_coeff_le M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem degree_bound_le_uniform (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem singular_etale_chart_of_normalized (hA : Sized_1 A m L) :
    CommonFormallyEtaleHypersurfaceChart (2 * δ * m) M.g.natDegree (projective_image_polynomial M A m n) := by
  have hle_103 : (projective_image_polynomial M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [projective_coefficient_transform, projective_coefficient_top, selected_monomial_transform, h1]
  have hle : (projective_image_polynomial M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [projective_coefficient_transform, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hle_103,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hle_103]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [projective_coefficient_transform, hi, ↓reduceIte]
  refine selected_monomial_transform_is_homogeneous ((nat_degree_projective_coeff_le M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem pow_dvd_remainder_coeff {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : value_1 φ t y M.g = 0)
    (hd : value_1 φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((monic_remainder M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (projective_image_polynomial M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (value_1 φ t y A / value_1 φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have h_loc_9622 : value_1 φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [value_1, eval₂_map]
  have hc : ∀ j, ((monic_remainder M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      value_1 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (projective_coefficient_polynomial M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
        eval₂_pow,
      ← h_loc_9622]
    rfl
  have hch := monic_remainder_eval_eq_zero M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, nat_degree_monic_remainder] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [projective_image_polynomial, eval₂_finsetSum]
  simp only [eval₂_monomial, eval_selected_monomial_transform]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_le_4657 : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : value_1 φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      value_1 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (value_1 φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h_le_4657]
  rw [hsplit, div_pow]
  field_simp
  rfl

private theorem parameter_expression_le_pow {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have h_loc_3705 : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ +
        6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 +
        24 * m +
        24 * δ + 15 := by positivity
    linarith
  have h_le_8209 : δ + 1 ≤ X := by rw [hX]; linarith
  have h_le_4943 : 0 ≤ X ^ 3 := by positivity
  have h_loc_7209 : 4 ≤ X ^ 2 := by nlinarith
  have h_le_7900 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have h_le_3515 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have h_loc_10578 : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem projective_coefficient_height_le (M : ProjectiveImageCriterion K δ Λ) (A : (𝓞 K)[X][X]) (hA : Sized_1 A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((monic_remainder M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    bivariate_coefficient_height (projective_image_polynomial M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have h_loc_17525 : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have h_le_6942 := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at h_le_6942
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (h_le_6942.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
        one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have h_ne_zero_134 : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have h_loc_5629 : ∀ j k, AbcStatement_1.ht ((projective_coefficient_polynomial M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
          1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (log_house_quotient_le (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => log_house_remainder_coeff_le M A hA j k) (fun k => (h_le_6942.2 k).trans hℓ) k).trans ?_
    have hp : (((monic_remainder M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (nat_degree_remainder_coeff_le M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (degree_bound_le_uniform M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) h_loc_17525)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast h_le_6942.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have mul_map_div_of_fixed : Real.log ((((monic_remainder M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((monic_remainder M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have h_lt_652 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have h_lt_1202 : 0 ≤ Real.log ((((monic_remainder M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
          (by linarith [(((monic_remainder M.g A M.monic).coeff j).natDegree.cast_nonneg :
              (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) +
      4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := singular_etale_chart_of_normalized (n := n) M A hA
  have hsub : (projective_image_polynomial M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : bivariate_coefficient_height (projective_image_polynomial M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (projective_coefficient_polynomial M A n j).support, AbcStatement_1.ht ((projective_coefficient_polynomial M A n j).coeff k) := by
    rw [bivariate_coefficient_height, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [hP_1]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [projective_coefficient_transform, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        height_selected_monomial_transform]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
            h_loc_5629 j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((projective_coefficient_polynomial M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (nat_degree_projective_coeff_le M A hA j).trans (degree_bound_le_uniform M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := parameter_expression_le_pow (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end analytic_image_condition_3

theorem height_bound_or_specialized_root : height_le_or_exists_specialized_root := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => integral_coordinate_criterion M i C y A n hgen hint j
  have hd : value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have eva_108 : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, eva_108, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [value_1] using h
  refine ⟨projective_image_polynomial M A m n, hgen.2.2 ▸ singular_etale_chart_of_normalized M A hA, projective_coefficient_height_le M A hA hnm hdvd,
    pow_dvd_remainder_coeff M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : value_1 (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have h_le_6942 := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at h_le_6942
    refine root_height_le_1 M.ne_zero h_le_6942.2 ?_
    simpa [value_1, eval_map] using hz
  · exact Or.inr ⟨_, pow_dvd_remainder_coeff M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end ExplicitBounds_1.NumberFieldPlaces_1
