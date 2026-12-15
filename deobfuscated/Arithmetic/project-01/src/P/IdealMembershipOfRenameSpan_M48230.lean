module
public import P.ChartPolynomialSubmodule_M70841
public import P.ExponentToIntInjective_M92735
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex MvPolynomialDegree

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def subset_exponent (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def erased_monomial_eval (J : Finset ι) : MvPolynomial ι B := monomial (subset_exponent J) 1

private theorem erased_monomial_pow (J : Finset ι) (N : ℕ) :
    (erased_monomial_eval J : MvPolynomial ι B) ^ N = monomial (N • subset_exponent J) 1 := by
  rw [erased_monomial_eval, monomial_pow, one_pow]

private theorem map_erased_monomial_pow (J : Finset ι) (N : ℕ) :
    polynomial_ring_hom ι B (erased_monomial_eval J ^ N) = AddMonoidAlgebra.single (supported_integer_weights J N) 1 := by
  rw [erased_monomial_pow, polynomial_ring_hom_monomial]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [exponent_to_int, subset_exponent, supported_integer_weights, hi]

private theorem variable_dvd_erased_monomial {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (erased_monomial_eval J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [subset_exponent, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev polynomial_coordinate_ring_1 := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev chart_index_type := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (polynomial_coordinate_ring_1 𝔞 c) (Ideal.Quotient.mk 𝔞 (erased_monomial_eval J)))

private def chart_evaluation_hom : MvPolynomial ι B →ₐ[B] chart_index_type 𝔞 c J :=
  (IsScalarTower.toAlgHom B (polynomial_coordinate_ring_1 𝔞 c) (chart_index_type 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (polynomial_coordinate_ring_1 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem chart_map_quotient_mk (p : MvPolynomial ι B) :
    chart_evaluation_hom 𝔞 c J p = algebraMap (polynomial_coordinate_ring_1 𝔞 c) (chart_index_type 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (polynomial_coordinate_ring_1 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem chart_variable_is_unit {i : ι} (hi : i ∈ J) : IsUnit (chart_evaluation_hom 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (variable_dvd_erased_monomial hi)) ?_
  rw [chart_map_quotient_mk]
  exact IsLocalization.Away.algebraMap_isUnit _

private def chart_index_of_weights (a : ι → ℤ) : chart_index_type 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((chart_variable_is_unit 𝔞 c h).unit ^ a i)
    else chart_evaluation_hom 𝔞 c J (X i) ^ (a i).toNat

private theorem chart_factor_zero : chart_index_of_weights 𝔞 c J 0 = 1 := by
  simp [chart_index_of_weights]

variable {J} in
private theorem laurent_eval_add {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    chart_index_of_weights 𝔞 c J (a + b) = chart_index_of_weights 𝔞 c J a * chart_index_of_weights 𝔞 c J b := by
  rw [chart_index_of_weights, chart_index_of_weights, chart_index_of_weights, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem laurent_eval_neg_mul {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    chart_index_of_weights 𝔞 c J (-a) * chart_index_of_weights 𝔞 c J a = 1 := by
  rw [← laurent_eval_add _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, chart_factor_zero]

private theorem laurent_eval_nat_exponent (d : ι →₀ ℕ) :
    chart_index_of_weights 𝔞 c J (exponent_to_int ι d) = chart_evaluation_hom 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    chart_index_of_weights]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, exponent_to_int]
  · simp [h, exponent_to_int]

private def polynomial_chart_map : polynomial_algebra_2 ι B →ₗ[B] chart_index_type 𝔞 c J :=
  Finsupp.linearCombination B (chart_index_of_weights 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem laurent_eval_eq_sum (f : polynomial_algebra_2 ι B) :
    polynomial_chart_map 𝔞 c J f = f.coeff.sum fun a r => r • chart_index_of_weights 𝔞 c J a := by
  simp [polynomial_chart_map, Finsupp.linearCombination_apply]

private theorem algebra_map_single (a : ι → ℤ) (r : B) :
    polynomial_chart_map 𝔞 c J (AddMonoidAlgebra.single a r) = r • chart_index_of_weights 𝔞 c J a := by
  simp [polynomial_chart_map]

variable {J} in
private theorem chart_map_mul {f g : polynomial_algebra_2 ι B} (hf : supported_on_variables J f) (hg : supported_on_variables J g) :
    polynomial_chart_map 𝔞 c J (f * g) = polynomial_chart_map 𝔞 c J f * polynomial_chart_map 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, laurent_eval_eq_sum, laurent_eval_eq_sum,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [algebra_map_single, laurent_eval_add _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem chart_map_polynomial (p : MvPolynomial ι B) :
    polynomial_chart_map 𝔞 c J (polynomial_ring_hom ι B p) = chart_evaluation_hom 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [polynomial_ring_hom_monomial, algebra_map_single, laurent_eval_nat_exponent, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem map_single_mul_polynomial {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    polynomial_chart_map 𝔞 c J (AddMonoidAlgebra.single a 1 * polynomial_ring_hom ι B p) =
      chart_index_of_weights 𝔞 c J a * chart_evaluation_hom 𝔞 c J p := by
  rw [chart_map_mul _ _ (supported_single ha 1) (polynomial_image_supported J p), algebra_map_single,
    one_smul, chart_map_polynomial]

end Ring

section AnalyticLocalSection

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem ideal_membership_of_rename_span (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : chart_evaluation_hom 𝔞 c J q = 0) : ∃ K : ℕ, erased_monomial_eval J ^ K * q ∈ 𝔞 := by
  rw [chart_map_quotient_mk, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (polynomial_coordinate_ring_1 𝔞 c) (Ideal.Quotient.mk 𝔞 (erased_monomial_eval J))))] at hq
  obtain ⟨⟨_, hm⟩, parabolic_lie_automorphism_iff_real⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (polynomial_coordinate_ring_1 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (erased_monomial_eval J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, h_le_5788⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have h_mem_1258 : X c ^ k * (erased_monomial_eval J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact h_le_5788
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (variable_dvd_erased_monomial (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : erased_monomial_eval J ^ (k + n) * q = t * (X c ^ k * (erased_monomial_eval J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t h_mem_1258

private theorem exists_supported_chart_preimage (hc : c ∈ J) (y : chart_index_type 𝔞 c J) :
    ∃ f, supported_on_variables J f ∧ polynomial_chart_map 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (polynomial_coordinate_ring_1 𝔞 c) (Ideal.Quotient.mk 𝔞 (erased_monomial_eval J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • subset_exponent J + Finsupp.single c m
  have hb : ∀ i ∉ J, exponent_to_int ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [exponent_to_int, b, subset_exponent, hi, hci]
  have h_monic_17 : (monomial b 1 : MvPolynomial ι B) = erased_monomial_eval J ^ n * X c ^ m := by
    rw [erased_monomial_pow, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * chart_evaluation_hom 𝔞 c J (monomial b 1) = chart_evaluation_hom 𝔞 c J q := by
    rw [h_monic_17, map_mul, map_pow, map_pow, chart_map_quotient_mk, chart_map_quotient_mk, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, chart_map_quotient_mk]
  refine ⟨AddMonoidAlgebra.single (-exponent_to_int ι b) 1 * polynomial_ring_hom ι B q,
    supported_single_mul (fun i hi => by simp [hb i hi]) (polynomial_image_supported J q), ?_⟩
  rw [map_single_mul_polynomial _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← laurent_eval_nat_exponent, mul_left_comm, laurent_eval_neg_mul _ _ hb, mul_one]

end AnalyticLocalSection

section Complex

variable [DecidableEq ι] [Fintype ι] (C : GradedFreeComplex ι B) (J : Finset ι)

private def polynomial_vector_submodule (n : ℕ) : Submodule B (Fin n → polynomial_algebra_2 ι B) :=
  Submodule.pi Set.univ fun _ => chart_polynomial_submodule_1 J

omit [DecidableEq ι] [Fintype ι] in
private theorem mem_supported_vectors_iff {J : Finset ι} {n : ℕ} {v : Fin n → polynomial_algebra_2 ι B} :
    v ∈ polynomial_vector_submodule J n ↔ ∀ l, supported_on_variables J (v l) := by
  simp [polynomial_vector_submodule, Submodule.mem_pi, mem_submodule_iff_supported]

private abbrev polynomial_boundary_map :
    (Fin (C.rank 1) → polynomial_algebra_2 ι B) →ₗ[B] (Fin (C.rank 0) → polynomial_algebra_2 ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (polynomial_ring_hom ι B))).restrictScalars B

private abbrev polynomial_chart :=
  polynomial_vector_submodule J (C.rank 0) ⧸ (Submodule.map (polynomial_boundary_map C) (polynomial_vector_submodule J (C.rank 1))).comap
    (polynomial_vector_submodule J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem differential_smul_polynomial (s : polynomial_algebra_2 ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    polynomial_boundary_map C (s • (polynomial_ring_hom ι B ∘ p)) = s • (polynomial_ring_hom ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev chart_coordinate_map :
    (Fin (C.rank 0) → polynomial_algebra_2 ι B) →ₗ[B] (Fin (C.rank 0) → chart_index_type 𝔞 c J) :=
  LinearMap.compLeft (polynomial_chart_map 𝔞 c J) _

variable {C J 𝔞 c}

private theorem chart_map_boundary_eq_zero
    (h_loc_2541 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → polynomial_algebra_2 ι B} (hw : ∀ l, supported_on_variables J (w l)) :
    chart_coordinate_map C J 𝔞 c (polynomial_boundary_map C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := exists_common_monomial_denominator w hw
  have hmem := (h_loc_2541 _).1 ⟨p, rfl⟩
  funext k
  rw [differential_smul_polynomial]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [map_single_mul_polynomial _ _ (neg_index_nonneg_outside _), chart_map_quotient_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem exists_supported_boundary (hc : c ∈ J)
    (h_loc_2541 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → polynomial_algebra_2 ι B} (wed_100 : ∀ k, supported_on_variables J (v k))
    (h0 : chart_coordinate_map C J 𝔞 c v = 0) : ∃ w, (∀ l, supported_on_variables J (w l)) ∧ polynomial_boundary_map C w = v := by
  obtain ⟨N, p, rfl⟩ := exists_common_monomial_denominator v wed_100
  have hp : ∀ k, chart_evaluation_hom 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [map_single_mul_polynomial _ _ (neg_index_nonneg_outside _)] at h
    have hu := laurent_eval_neg_mul 𝔞 c (J := J) (a := supported_integer_weights J N)
      (fun i hi => by simp [supported_integer_weights, hi])
    calc chart_evaluation_hom 𝔞 c J (p k)
        = chart_index_of_weights 𝔞 c J (supported_integer_weights J N) *
          (chart_index_of_weights 𝔞 c J (-supported_integer_weights J N) * chart_evaluation_hom 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (chart_index_of_weights _ _ _ (supported_integer_weights J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => ideal_membership_of_rename_span 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((erased_monomial_eval J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (h_loc_2541 _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-supported_integer_weights J ↑(N + K')) (1 : B) • (polynomial_ring_hom ι B ∘ u),
    fun l => supported_single_mul (neg_index_nonneg_outside _) (polynomial_image_supported J _), ?_⟩
  have he : -supported_integer_weights J ↑(N + K') + supported_integer_weights J ↑K' = -supported_integer_weights J N := by
    funext i
    simp only [supported_integer_weights, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [differential_smul_polynomial, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    map_erased_monomial_pow, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def quotient_evaluation_at_solution
    (h_loc_2541 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    polynomial_chart C J →ₗ[B] (Fin (C.rank 0) → chart_index_type 𝔞 c J) :=
  Submodule.liftQ _ (chart_coordinate_map C J 𝔞 c ∘ₗ (polynomial_vector_submodule J (C.rank 0)).subtype) (by
    rintro ⟨v, wed_100⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change polynomial_boundary_map C w = v at hwv
    rw [LinearMap.mem_ker]
    change chart_coordinate_map C J 𝔞 c v = 0
    rw [← hwv]
    exact chart_map_boundary_eq_zero h_loc_2541 (mem_supported_vectors_iff.1 hw))

private theorem bijective_chart_comparison (hc : c ∈ J)
    (h_loc_2541 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (quotient_evaluation_at_solution (J := J) (c := c) h_loc_2541) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, wed_100⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      exists_supported_boundary hc h_loc_2541 (mem_supported_vectors_iff.1 wed_100) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, mem_supported_vectors_iff.2 hw, hwv⟩)
  · choose f hf using fun k => exists_supported_chart_preimage 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, mem_supported_vectors_iff.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem flat_chart_module [Finite ι] (hc : c ∈ J)
    (h_loc_2541 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (polynomial_coordinate_ring_1 𝔞 c)] : Module.Flat B (polynomial_chart C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → chart_index_type 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => chart_index_type 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (bijective_chart_comparison hc h_loc_2541))

end Complex

section Retract

variable [Fintype ι] (C : GradedFreeComplex ι B) (J : Finset ι) (d : ℤ)

private def polynomial_vector_endomorphism (k : ℕ) :
    (Fin (C.rank k) → polynomial_algebra_2 ι B) →ₗ[B] (Fin (C.rank k) → polynomial_algebra_2 ι B) :=
  LinearMap.pi fun l => graded_polynomial_operator (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem projection_mem_filtered_submodule {k : ℕ} {v : Fin (C.rank k) → polynomial_algebra_2 ι B}
    (wed_100 : ∀ l, supported_on_variables J (v l)) : polynomial_vector_endomorphism C d k v ∈ C.chart_polynomial_submodule k J d :=
  fun l => ⟨supported_degree_projection _ (wed_100 l), homogeneous_iff_mem_submodule.2 (degree_projection_mem_grade _ _)⟩

private theorem degree_projection_eq_self {k : ℕ} {v : Fin (C.rank k) → polynomial_algebra_2 ι B}
    (wed_100 : v ∈ C.chart_polynomial_submodule k J d) : polynomial_vector_endomorphism C d k v = v :=
  funext fun l => homogeneous_projection_eq_self (homogeneous_iff_mem_submodule.1 (wed_100 l).2)

private theorem filtered_submodule_le_supported (k : ℕ) :
    C.chart_polynomial_submodule k J d ≤ polynomial_vector_submodule J (C.rank k) :=
  fun _ wed_100 => mem_supported_vectors_iff.2 fun l => (wed_100 l).1

private theorem degree_projection_boundary (w : Fin (C.rank 1) → polynomial_algebra_2 ι B) :
    polynomial_vector_endomorphism C d 0 (polynomial_boundary_map C w) = polynomial_boundary_map C (polynomial_vector_endomorphism C d 1 w) := by
  funext k
  simp only [polynomial_vector_endomorphism, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, degree_projection_mul_homogeneous _ (map_homogeneous_mem_grade hh)]

private def filtered_to_supported : C.graded_component J d →ₗ[B] polynomial_chart C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (filtered_submodule_le_supported C J d 0)) (by
    rintro ⟨v, wed_100⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, filtered_submodule_le_supported C J d 1 hw, hwv⟩)))

private def supported_to_filtered : polynomial_chart C J →ₗ[B] C.graded_component J d :=
  Submodule.mapQ _ _ ((polynomial_vector_endomorphism C d 0 ∘ₗ (polynomial_vector_submodule J (C.rank 0)).subtype).codRestrict
    (C.chart_polynomial_submodule 0 J d) fun v => projection_mem_filtered_submodule C J d (mem_supported_vectors_iff.1 v.2)) (by
    rintro ⟨v, wed_100⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change polynomial_boundary_map C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨polynomial_vector_endomorphism C d 1 w, projection_mem_filtered_submodule C J d (mem_supported_vectors_iff.1 hw), ?_⟩))
    rw [← degree_projection_boundary, hwv]
    rfl)

private theorem graded_retraction_comp_inclusion :
    supported_to_filtered C J d ∘ₗ filtered_to_supported C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (degree_projection_eq_self C J d v.2))

end Retract

theorem laurent_polynomial_result : graded_component_flat_of_localizations := by
  intro ι B _ _ C 𝔞 _ h_loc_2541 exists_chain_preimage J blo_104 d
  classical
  obtain ⟨c, hc⟩ := blo_104
  have := exists_chain_preimage c
  have := flat_chart_module hc h_loc_2541 (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (filtered_to_supported C J d) (supported_to_filtered C J d)
    (graded_retraction_comp_inclusion C J d)

end w_arith.AbelianHeights_1.curve_open_pair_data
