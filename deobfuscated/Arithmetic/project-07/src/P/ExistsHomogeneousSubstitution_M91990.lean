module
public import P.PolynomialSpecializationObstruction_M32748

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial Corollaries_1.Curves_1 IntermediateField

namespace polynomial_specialization_obstruction

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def integer_matrix_to_field (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem map_generated_polynomial_eq_aeval (p : k[X]) : algebraMap k⟮t⟯ K (integer_matrix_to_field t p) = aeval t p := by
  rw [integer_matrix_to_field, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem aeval_map_integer_matrix (P : k[X][X]) :
    aeval y (P.map (integer_matrix_to_field t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext map_generated_polynomial_eq_aeval

theorem integer_matrix_map_injective_1 (ht : Transcendental k t) : Function.Injective (integer_matrix_to_field (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [map_generated_polynomial_eq_aeval, map_generated_polynomial_eq_aeval] at this
  exact (transcendental_iff_injective.mp ht) this

theorem rational_eval_of_projective_valuation (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem finite_dimensional_of_algebraic_subextension (hM : IntegralProjectiveFamily G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem adjoin_eq_top_of_consecutive_orders (hM : IntegralProjectiveFamily G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem minimal_polynomial_degree_over_adjoin (hM : IntegralProjectiveFamily G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := finite_dimensional_of_algebraic_subextension hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    adjoin_eq_top_of_consecutive_orders hM, IntermediateField.finrank_top']

theorem eq_zero_of_eval_zero_of_degree_lt (hM : IntegralProjectiveFamily G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := finite_dimensional_of_algebraic_subextension hM
  have hinj := integer_matrix_map_injective_1 hM.transcendental
  have h1 : aeval y (P.map (integer_matrix_to_field t)) = 0 := by rw [aeval_map_integer_matrix]; exact h0
  by_contra eva_108
  have hne' : P.map (integer_matrix_to_field t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr eva_108
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [minimal_polynomial_degree_over_adjoin hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem exists_clear_denominators (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (integer_matrix_to_field t) = C (integer_matrix_to_field t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, map_generated_polynomial_eq_aeval, map_generated_polynomial_eq_aeval, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem exists_reduced_fraction_representation (hM : IntegralProjectiveFamily G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := finite_dimensional_of_algebraic_subextension hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := integer_matrix_map_injective_1 hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [adjoin_eq_top_of_consecutive_orders hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := minimal_polynomial_degree_over_adjoin hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := exists_clear_denominators (p %ₘ minpoly k⟮t⟯ y)
  have hb' : integer_matrix_to_field t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← minimal_polynomial_degree_over_adjoin hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← aeval_map_integer_matrix, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      map_generated_polynomial_eq_aeval]
    rfl

theorem span_finrank_bound (hM : IntegralProjectiveFamily G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := finite_dimensional_of_algebraic_subextension hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := integer_matrix_map_injective_1 hM.transcendental
  set c := (G.map (integer_matrix_to_field t)).leadingCoeff with hc
  have hG : G.map (integer_matrix_to_field t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [aeval_map_integer_matrix]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, minimal_polynomial_degree_over_adjoin hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (integer_matrix_to_field t)) (by rw [aeval_map_integer_matrix]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := exists_clear_denominators (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (integer_matrix_to_field t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def exists_homogeneous_substitution (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem map_homogeneous_substitution (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (exists_homogeneous_substitution μ P b r).map (mapRingHom f) = exists_homogeneous_substitution (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [exists_homogeneous_substitution, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def principal_minor_matrix (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem principal_minor_matrix_map (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    principal_minor_matrix (P.map (mapRingHom f)) (b.map f) j i i₀ = f (principal_minor_matrix P b j i i₀) := by
  simp only [principal_minor_matrix, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem principal_minor_scalar_multiple_eq_zero (c : R) (b : R[X]) (j i i₀ : ℕ) : principal_minor_matrix (C (C c * b)) b j i i₀ = 0 := by
  simp only [principal_minor_matrix, coeff_C]
  split_ifs <;> simp
  ring

def bivariate_of_coefficients {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem map_coefficient_polynomial {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (bivariate_of_coefficients c).map (mapRingHom f) = bivariate_of_coefficients (fun p => f (c p)) := by
  simp [bivariate_of_coefficients, Polynomial.map_sum]

theorem reconstruct_indexed_coefficients {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    bivariate_of_coefficients (indexed_coefficients n G) = G := by
  ext j i
  have h_loc_5629 : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (indexed_coefficients n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, indexed_coefficients]
      split_ifs with h1 <;> simp_all
    · have eva_108 : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [eva_108, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [bivariate_of_coefficients, finsetSum_coeff, h_loc_5629]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ eva_108
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) eva_108
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def complex_coeff_set [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem coeff_mem_complex_coeff_set [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ complex_coeff_set P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem ne_zero_of_mem_coeff_set [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ complex_coeff_set P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem exists_common_number_field (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem exists_bivariate_lift_of_coeff_mem_range (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  exists_common_number_field (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := exists_common_number_field f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem map_ne_zero_of_is_unit_coeff [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section h_arg_1075
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def auxiliary_substitution_3 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem auxiliary_substitution_of_nonzero {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : auxiliary_substitution_3 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (auxiliary_substitution_3 (A := A) S) R] (h : IsUnit (algebraMap A k (auxiliary_substitution_3 S)))
include hS

theorem linear_disjointness_of_preserves_independence : Function.Injective (IsLocalization.Away.lift (auxiliary_substitution_3 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (auxiliary_substitution_of_nonzero hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem exists_unit_lifting_element {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (auxiliary_substitution_3 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ auxiliary_substitution_3 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (auxiliary_substitution_3 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem is_unit_of_localization_lift_mem {u : R} (hu : IsLocalization.Away.lift (auxiliary_substitution_3 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, wed_100, hvu⟩ := exists_unit_lifting_element S R h hu
  rwa [← linear_disjointness_of_preserves_independence S hS R h hvu]

end h_arg_1075

theorem eval_homogeneous_substitution_3 {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (exists_homogeneous_substitution μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [exists_homogeneous_substitution, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem exists_nonzero_principal_minor {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, principal_minor_matrix P b j i b.natDegree ≠ 0 := by
  by_contra szp_100
  push Not at szp_100
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := szp_100 j i
  rw [principal_minor_matrix, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end polynomial_specialization_obstruction

open polynomial_specialization_obstruction in
theorem polynomial_specialization_obstruction_holds : polynomial_specialization_obstruction := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, h_loc_4679, h_loc_12352⟩ : ∃ x : K, IsAlgebraic (prime_local_ring ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, finite_dimensional_of_algebraic_subextension hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_ne_zero_379⟩ := h_loc_4679
  obtain ⟨P, b, analytic_polynomial_condition_of_special_linear, hPdeg, hPx⟩ := exists_reduced_fraction_representation hM x
  obtain ⟨E, Q, h_loc_1940, h_le_784⟩ := span_finrank_bound hM (H := exists_homogeneous_substitution μ P b μ.natDegree)
    (by rw [eval_homogeneous_substitution_3 μ P b le_rfl hPx, h_ne_zero_379, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply h_loc_12352 c
    have hb' := rational_eval_of_projective_valuation hM.transcendental analytic_polynomial_condition_of_special_linear
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := exists_nonzero_principal_minor analytic_polynomial_condition_of_special_linear hPb
  set G₀ := prime_local_polynomial ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (prime_local_ring ℘) := complex_coeff_set P ∪ complex_coeff_set (C b) ∪ complex_coeff_set (C μ) ∪ complex_coeff_set (C E) ∪
    complex_coeff_set Q ∪ {principal_minor_matrix P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with h_arg_6805
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [h_arg_6805, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact ne_zero_of_mem_coeff_set h
      | (subst h; assumption)
  have eq_zero_of_rat_mul_integral := auxiliary_substitution_of_nonzero (A := coefficient_index_type n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S)
  refine ⟨f, fun h_arg_1723 => eq_zero_of_rat_mul_integral ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_arg_1723
  have h_loc_15612 : IsUnit (algebraMap (coefficient_index_type n ⧸ ℘) (prime_local_ring ℘) (auxiliary_substitution_3 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr eq_zero_of_rat_mul_integral).isUnit
  have h_inj_60 := linear_disjointness_of_preserves_independence S hS (Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S)) h_loc_15612
  have hrange := fun {z : prime_local_ring ℘} (hz : z ∈ S) =>
    exists_unit_lifting_element S (Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S)) h_loc_15612 hz
  have hU := fun {u : Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S)} (hu : _ ∈ S) =>
    is_unit_of_localization_lift_mem S hS (Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S)) h_loc_15612 (u := u) hu
  have h_loc_12117 := IsLocalization.Away.lift_eq (S := Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S))
    (auxiliary_substitution_3 S) h_loc_15612
  set ι := IsLocalization.Away.lift (S := Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S))
    (auxiliary_substitution_3 S) h_loc_15612
  have rea_104 : ∀ T : (prime_local_ring ℘)[X][X], complex_coeff_set T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (coeff_mem_complex_coeff_set h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (prime_local_ring ℘)[X], complex_coeff_set (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using rea_104 (C p) hp 0 i
  have h_subset_128 : complex_coeff_set P ⊆ S := fun z hz => by simp [h_arg_6805, hz]
  have h_subset_67 : complex_coeff_set (C b) ⊆ S := fun z hz => by simp [h_arg_6805, hz]
  have h_subset_57 : complex_coeff_set (C μ) ⊆ S := fun z hz => by simp [h_arg_6805, hz]
  have h_subset_123 : complex_coeff_set (C E) ⊆ S := fun z hz => by simp [h_arg_6805, hz]
  have h_subset_122 : complex_coeff_set Q ⊆ S := fun z hz => by simp [h_arg_6805, hz]
  obtain ⟨P', hP'⟩ := exists_bivariate_lift_of_coeff_mem_range ι P (rea_104 P h_subset_128)
  obtain ⟨Q', hQ'⟩ := exists_bivariate_lift_of_coeff_mem_range ι Q (rea_104 Q h_subset_122)
  obtain ⟨b', hb'⟩ := exists_common_number_field ι b (hr1 b h_subset_67)
  obtain ⟨μ', hμ'⟩ := exists_common_number_field ι μ (hr1 μ h_subset_57)
  obtain ⟨E', hle_121⟩ := exists_common_number_field ι E (hr1 E h_subset_123)
  obtain ⟨G', h_arg_9745⟩ : ∃ G' : (Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S))[X][X],
      G' = bivariate_of_coefficients (fun p => algebraMap (coefficient_index_type n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [h_arg_9745, map_coefficient_polynomial, hG₀, prime_local_polynomial, bivariate_of_coefficients]
    simp only [h_loc_12117]
  have h_inj_89 : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ h_inj_60)
  have local_valuation_transfer_of_variable_family : C E' * exists_homogeneous_substitution μ' P' b' μ.natDegree = G' * Q' := by
    apply h_inj_89
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_homogeneous_substitution, coe_mapRingHom, hle_121, hμ', hP', hb', hG', hQ',
      h_le_784]
  have hUp : ∀ (p' : (Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S))[X]) (p : (prime_local_ring ℘)[X]),
      p'.map ι = p → p ≠ 0 → complex_coeff_set (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := coeff_mem_complex_coeff_set (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have h_le_374 := hUp E' E hle_121 h_loc_1940 h_subset_123
  have h_subset_15 := hUp b' b hb' analytic_polynomial_condition_of_special_linear h_subset_67
  have hμU := hUp μ' μ hμ' hμ0 h_subset_57
  have h_mem_1579 : IsUnit (principal_minor_matrix P' b' j i b.natDegree) := by
    apply hU
    rw [← principal_minor_matrix_map, hP', hb']
    simp [h_arg_6805]
  have h_loc_12716 : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [h_arg_6805]
  intro F _ _ K' _ _ G t' y' h_loc_11649 hM' exists_weighted_homogeneous_monic_relation h_loc_15186
  let φ : coefficient_index_type n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (indexed_coefficients n G)).toRingHom (fun p hp => h_loc_15186.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (indexed_coefficients n G) p := fun p => rfl
  have h_ne_zero_347 : IsUnit (φ (auxiliary_substitution_3 S)) := by
    rw [← hf, hφ]
    exact h_loc_15186.2.isUnit
  have h_loc_23242 := IsLocalization.Away.lift_eq (S := Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S))
    (auxiliary_substitution_3 S) h_ne_zero_347
  set ψ := IsLocalization.Away.lift (S := Localization.Away (auxiliary_substitution_3 (A := coefficient_index_type n ⧸ ℘) S))
    (auxiliary_substitution_3 S) h_ne_zero_347
  have h_loc_24078 : G'.map (mapRingHom ψ) = G := by
    rw [h_arg_9745, map_coefficient_polynomial]
    conv_rhs => rw [← reconstruct_indexed_coefficients (G := G) exists_weighted_homogeneous_monic_relation]
    congr 1
    funext p
    rw [h_loc_23242, hφ, MvPolynomial.aeval_X]
  have h_loc_19712 : G.coeff d ≠ 0 := by
    intro h0
    apply (h_loc_12716.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, h_loc_24078, h0, coeff_zero]
  have h_loc_16191 : C (E'.map ψ) * exists_homogeneous_substitution (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) local_valuation_transfer_of_variable_family
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, map_homogeneous_substitution, h_loc_24078, coe_mapRingHom] at this
  have h_loc_15811 := map_ne_zero_of_is_unit_coeff ψ h_le_374
  have h_loc_4172 := map_ne_zero_of_is_unit_coeff ψ h_subset_15
  have h_loc_4822 := map_ne_zero_of_is_unit_coeff ψ hμU
  have exi_115 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_loc_16191
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at exi_115
  have hbt := rational_eval_of_projective_valuation hM'.transcendental h_loc_4172
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_le_417 : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective h_inj_60])
  rw [eval_homogeneous_substitution_3 _ _ _ h_le_417 hx'] at exi_115
  have scaled_root_bound : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp exi_115 with h | h
    · exact absurd h (rational_eval_of_projective_valuation hM'.transcendental h_loc_15811)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_loc_11649.2 x' ⟨μ'.map ψ, h_loc_4822, scaled_root_bound⟩
  have house_zero_2 : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply eq_zero_of_eval_zero_of_degree_lt hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ h_inj_60)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero h_loc_19712
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (h_mem_1579.map ψ).ne_zero
  rw [← principal_minor_matrix_map, sub_eq_zero.mp house_zero_2, principal_minor_scalar_multiple_eq_zero]

end w_arith.tower_pairing_criterion
