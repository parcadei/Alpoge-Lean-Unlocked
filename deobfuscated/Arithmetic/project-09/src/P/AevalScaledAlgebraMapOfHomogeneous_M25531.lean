import P.WeightedFramePolynomials_M56032

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.PolynomialFieldGenerators

theorem aeval_scaled_algebra_map_of_homogeneous {σ R L : Type*} [CommSemiring R] [CommSemiring L] [Algebra R L]
    {φ : MvPolynomial σ R} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L) (v : σ → L) :
    aeval (fun i => c * v i) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ α.support, α i = d := by
    have := hφ (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

variable {k : Type} [Field k]

def selected_monomial_transform {N : ℕ} (a : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  ∑ i ∈ Finset.range (a.totalDegree + 1), homogeneousComponent i a * X 0 ^ (a.totalDegree - i)

theorem selected_monomial_transform_is_homogeneous {N : ℕ} (a : MvPolynomial (Fin (N + 1)) k) :
    (selected_monomial_transform a).IsHomogeneous a.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ a.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simpa [Nat.add_sub_cancel' hi] using
    (homogeneousComponent_isHomogeneous i a).mul (isHomogeneous_X_pow (R := k) (0 : Fin (N + 1))
        (a.totalDegree - i))

theorem evaluation_compatible_of_normalized {L : Type} [CommRing L] [Algebra k L] {N : ℕ} (x : Fin (N + 1) → L) (hx : x
    0 = 1)
    (a : MvPolynomial (Fin (N + 1)) k) : aeval x (selected_monomial_transform a) = aeval x a := by
  conv_rhs => rw [← sum_homogeneousComponent a]
  simp [selected_monomial_transform, map_sum, hx]

variable {K : Type} [Field K] [Algebra k K]

theorem exists_separable_polynomial_relation (Y : ProjectiveImageCriterion k K) (z : K) : ∃ (d : ℕ) (F G : MvPolynomial (Fin (Y.M + 1)) k),
    F.IsHomogeneous d ∧ G.IsHomogeneous d ∧ aeval Y.x G ≠ 0 ∧ z * aeval Y.x G = aeval Y.x F := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range Y.x) := by rw [Y.integral_comparison_eq]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hz ⊢
  by_cases hb : aeval Y.x b = 0
  · refine ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, ?_⟩
    simp [hb]
  refine ⟨a.totalDegree + b.totalDegree, selected_monomial_transform a * X 0 ^ b.totalDegree,
    selected_monomial_transform b * X 0 ^ a.totalDegree, (selected_monomial_transform_is_homogeneous a).mul (isHomogeneous_X_pow _ _),
        ?_, ?_, ?_⟩
  · have h := (selected_monomial_transform_is_homogeneous b).mul (isHomogeneous_X_pow (R := k) (0 : Fin (Y.M + 1))
      a.totalDegree)
    rwa [Nat.add_comm b.totalDegree a.totalDegree] at h
  · simpa [evaluation_compatible_of_normalized Y.x Y.x_zero, Y.x_zero] using hb
  · simp only [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, mul_one, evaluation_compatible_of_normalized Y.x Y.x_zero]
    field_simp

theorem exists_common_homogeneous_denominator (Y : ProjectiveImageCriterion k K) {ι : Type} [Finite ι] (z : ι → K) :
    ∃ (e : ℕ) (B : MvPolynomial (Fin (Y.M + 1)) k) (F : ι → MvPolynomial (Fin (Y.M + 1)) k),
        B.IsHomogeneous e ∧
      (∀ l, (F l).IsHomogeneous (e + 1)) ∧ aeval Y.x B ≠ 0 ∧ ∀ l, z l * aeval Y.x B = aeval Y.x (F
          l) := by
  classical
  have := Fintype.ofFinite ι
  choose d F G hF hG hne_106 hz using fun l => exists_separable_polynomial_relation Y (z l)
  refine ⟨∑ l, d l, ∏ l, G l, fun l => X 0 * F l * ∏ l' ∈ Finset.univ.erase l, G l',
    IsHomogeneous.prod _ _ _ fun l _ => hG l, fun l => ?_, ?_, fun l => ?_⟩
  · have h := ((isHomogeneous_X k (0 : Fin (Y.M + 1))).mul (hF l)).mul
      (IsHomogeneous.prod (Finset.univ.erase l) _ _ fun l' _ => hG l')
    convert h using 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun l _ => hne_106 l
  · rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, hz l]
    simp [Y.x_zero, map_prod]

section Transfer

variable {N : ℕ} {ι : Type} (F : ι → MvPolynomial (Fin N) k) (B : MvPolynomial (Fin N) k) (Q :
    MvPolynomial ι k)

def homogenized_component_evaluation : MvPolynomial (Fin N) k :=
  ∑ d ∈ Finset.range (Q.totalDegree + 1), aeval F (homogeneousComponent d Q) * B ^ (Q.totalDegree -
      d)

variable {F B}

theorem homogeneous_substitution_degree_1 {e : ℕ} (hF : ∀ l, (F l).IsHomogeneous e) (hB : B.IsHomogeneous
    e) :
    (homogenized_component_evaluation F B Q).IsHomogeneous (e * Q.totalDegree) := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd : d ≤ Q.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := ((homogeneousComponent_isHomogeneous d Q).aeval F hF).mul (hB.pow (Q.totalDegree - d))
  rwa [← mul_add, Nat.add_sub_cancel' hd] at h

theorem aeval_cleared_substitution {L : Type} [Field L] [Algebra k L] (v : Fin N → L) (wed_100 : aeval v B ≠ 0) :
    aeval v (homogenized_component_evaluation F B Q) =
      aeval v B ^ Q.totalDegree * aeval (fun l => aeval v (F l) / aeval v B) Q := by
  have key : ∀ d ∈ Finset.range (Q.totalDegree + 1), aeval v (aeval F (homogeneousComponent d Q) *
      B ^ (Q.totalDegree - d)) = aeval v B ^ Q.totalDegree *
        aeval (fun l => aeval v (F l) / aeval v B) (homogeneousComponent d Q) := by
    intro d hd
    have hd : d ≤ Q.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have h1 : aeval v (aeval F (homogeneousComponent d Q)) =
        aeval (fun l => aeval v (F l)) (homogeneousComponent d Q) := by
      rw [← AlgHom.comp_apply, comp_aeval]
    have h2 : (fun l => aeval v (F l)) = fun l => aeval v B * (aeval v (F l) / aeval v B) := by
      funext l; field_simp
    rw [map_mul, h1, h2, aeval_scaled_algebra_map_of_homogeneous (homogeneousComponent_isHomogeneous d Q),
        map_pow,
      ← Nat.add_sub_cancel' hd, pow_add, Nat.add_sub_cancel_left]
    ring
  rw [homogenized_component_evaluation, map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum,
      sum_homogeneousComponent]

theorem homogeneous_specialization_of_family [Algebra k ℂ] {e : ℕ} (hF : ∀ l, (F l).IsHomogeneous e) (hB : B.IsHomogeneous
    e)
    {x : Fin N → K} {S : Set (Space_1 N)} (hS : coordinate_locus_condition (k := k) x S) {y : Space_1 N} (hy : y ∈ S)
    (h_loc_11024 : aeval x B ≠ 0) (h_loc_8880 : aeval y B ≠ 0) (hQ : aeval (fun l => aeval x (F l) / aeval x B) Q =
        0) :
    aeval (fun l => aeval y (F l) / aeval y B) Q = 0 := by
  have h0 : aeval x (homogenized_component_evaluation F B Q) = 0 := by rw [aeval_cleared_substitution Q x h_loc_11024, hQ, mul_zero]
  have h1 := ((hS y).1 hy).2 _ _ (homogeneous_substitution_degree_1 Q hF hB) h0
  rw [aeval_cleared_substitution Q y h_loc_8880] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ h_loc_8880)

end Transfer

end w_arith.Hyperbolic_1.PolynomialFieldGenerators
