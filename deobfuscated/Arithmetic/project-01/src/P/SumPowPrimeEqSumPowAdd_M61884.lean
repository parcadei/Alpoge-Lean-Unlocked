module
public import P.PolynomialValuationCondition_M36517

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.integral_presentation_of_lifted_basis
open MvPolynomial
open scoped NNReal

private theorem sum_pow_prime_eq_sum_pow_add {R ι : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (y : ι → R) : ∃ r, (∑ i ∈ s, y i) ^ p = ∑ i ∈ s, y i ^ p + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨r₁, hr₁⟩ := ih
    obtain ⟨r₂, hr₂⟩ := exists_add_pow_prime_eq hp (y a) (∑ i ∈ s, y i)
    refine ⟨r₁ + y a * (∑ i ∈ s, y i) * r₂, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr₂, hr₁]
    ring

public theorem valuation_polynomial_bound_7 : polynomial_valuation_condition_3 := by
  intro F _ _ s v g T P hconst hT h_loc_15541 h_loc_16179 hunit height_ratio_le exists_weighted_homogeneous_monic_relation hP
  classical
  have hp : s.p.Prime := s.prime
  have hvp : v (s.p : F) < 1 := by
    have h := hconst (s.p : base_field)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hmono : ∀ (m : Fin g →₀ ℕ) (a : base_field), v (aeval T (monomial m a)) ≤ s.v a := by
    intro m a
    rw [aeval_monomial, map_mul, hconst, Finsupp.prod, map_prod]
    calc s.v a * ∏ i ∈ m.support, v (T i ^ m i) ≤ s.v a * 1 := by
          gcongr
          exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
      _ = s.v a := mul_one _
  choose N hN h_loc_23878 using fun m => h_loc_15541 (P.coeff m) (h_loc_16179 m)
  set p := s.p with h_loc_5588
  let e : (Fin g →₀ ℕ) → base_field := fun m => P.coeff m ^ p ^ (N m - 1)
  have h_loc_10544 : ∀ m, e m ^ p = P.coeff m ^ p ^ N m := fun m => by
    simp only [e]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (hN m)]
  have h_le_1166 : ∀ m, s.v (e m) ≤ 1 := fun m => by
    simp only [e]
    rw [map_pow]
    exact pow_le_one' (h_loc_16179 m) _
  let U := P.support.filter fun m => s.v (P.coeff m) = 1
  let mat_110 : (Fin g →₀ ℕ) → (Fin g →₀ ℕ) := fun m => Finsupp.mapRange (· / p) (Nat.zero_div p) m
  have h_loc_2946 : ∀ m ∈ U, p • mat_110 m = m := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    ext j
    simp only [mat_110, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (height_ratio_le m hm' j)
  have hinj : ∀ m ∈ U, ∀ m' ∈ U, mat_110 m = mat_110 m' → m = m' := by
    intro m hm m' hm' h
    rw [← h_loc_2946 m hm, ← h_loc_2946 m' hm', h]
  let Q : MvPolynomial (Fin g) base_field := ∑ m ∈ U, monomial (mat_110 m) (e m)
  have one_sub_commutes_ad : ∀ m', Q.coeff m' = ∑ m ∈ U, if mat_110 m = m' then e m else 0 := by
    intro m'
    simp only [Q, coeff_sum, coeff_monomial]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro m'
    rw [one_sub_commutes_ad]
    refine s.v.map_sum_le fun m _ => ?_
    split_ifs
    · exact h_le_1166 m
    · rw [map_zero]
      exact zero_le_one
  · obtain ⟨m₀, hm₀⟩ := hunit
    have h_mem_1484 : m₀ ∈ U := Finset.mem_filter.2
      ⟨mem_support_iff.2 fun h => by rw [h, map_zero] at hm₀; exact zero_ne_one hm₀, hm₀⟩
    refine ⟨mat_110 m₀, ?_⟩
    rw [one_sub_commutes_ad, Finset.sum_eq_single m₀ (fun m hm eva_108 => if_neg fun h => eva_108 (hinj m hm m₀ h_mem_1484 h))
      (fun h => absurd h_mem_1484 h), if_pos rfl]
    simp only [e]
    rw [map_pow, hm₀, one_pow]
  · refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by simpa using exists_weighted_homogeneous_monic_relation)]
    intro m hm
    refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
    have h_loc_19757 : (m.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree (Finset.mem_filter.1 hm).1
    have hsum : ∑ j, m j = p * ∑ j, (m j / p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (Nat.mul_div_cancel' (height_ratio_le m (Finset.mem_filter.1 hm).2 j)).symm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h_loc_19757
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [mat_110, Finsupp.mapRange_apply, id]
    have h2 : 2 ≤ p := hp.two_le
    by_contra hcon
    push_neg at hcon
    nlinarith
  · have h_le_1333 : ∀ m, v (aeval T (monomial (mat_110 m) (e m))) ≤ 1 := fun m => (hmono _ _).trans (h_le_1166 m)
    let y : (Fin g →₀ ℕ) → v.integer := fun m => ⟨aeval T (monomial (mat_110 m) (e m)), h_le_1333 m⟩
    obtain ⟨r, hr⟩ := sum_pow_prime_eq_sum_pow_add hp U y
    have hr' : (aeval T Q) ^ p = ∑ m ∈ U, aeval T (monomial (mat_110 m) (e m)) ^ p + p * (r : F) := by
      have h := congrArg Subtype.val hr
      push_cast at h
      rw [show aeval T Q = ∑ m ∈ U, aeval T (monomial (mat_110 m) (e m)) from map_sum _ _ _]
      exact h
    have h_mem_2361 : ∀ m ∈ U, aeval T (monomial (mat_110 m) (e m)) ^ p = aeval T (monomial m (e m ^ p)) := by
      intro m hm
      rw [← map_pow, monomial_pow, h_loc_2946 m hm]
    have h_loc_1950 : aeval T P = ∑ m ∈ U, aeval T (monomial m (P.coeff m)) +
        ∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Finset.sum_filter_add_sum_filter_not]
    have hdiff : aeval T Q ^ p = aeval T P + ((∑ m ∈ U, aeval T (monomial m (e m ^ p - P.coeff m)) +
        -∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m))) +
        p * (r : F)) := by
      rw [hr', h_loc_1950, Finset.sum_congr rfl h_mem_2361]
      simp only [map_sub, Finset.sum_sub_distrib]
      ring
    have hlt : v (aeval T Q ^ p) < 1 := by
      rw [hdiff]
      refine v.map_add_lt hP (v.map_add_lt (v.map_add_lt ?_ ?_) ?_)
      · refine v.map_sum_lt one_ne_zero fun m _ => lt_of_le_of_lt (hmono _ _) ?_
        rw [h_loc_10544]
        exact h_loc_23878 m
      · rw [Valuation.map_neg]
        refine v.map_sum_lt one_ne_zero fun m hm => lt_of_le_of_lt (hmono _ _) ?_
        exact lt_of_le_of_ne (h_loc_16179 m) (Finset.mem_filter.1 hm).2
      · rw [map_mul]
        calc v (p : F) * v (r : F) ≤ v (p : F) * 1 := by gcongr; exact r.2
          _ < 1 := by rw [mul_one]; exact hvp
    rw [map_pow] at hlt
    by_contra h
    push_neg at h
    exact absurd hlt (not_lt.2 (one_le_pow₀ h))

end w_arith.AbelianHeights_1.Dual.integral_presentation_of_lifted_basis
