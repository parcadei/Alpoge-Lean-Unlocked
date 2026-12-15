import Mathlib
import P.PlaceBoundConstMul_M16410
import P.EqZeroOfInverseEval_M13901
import P.ModularAnalyticIndex_M87824
import P.ExistsColumnChoiceForDetProduct_M62630
import P.PolynomialNormMulLe_M72770
import P.ExistsQuarticDuplicationMatrix_M96336
import P.ContDiffClmApplyOfContDiff_M21854

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.CoefficientValuation_1

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.M residue_matrix_condition_6.E residue_matrix_condition_6.G IntermediateField residue_matrix_condition_6.M.ModularMatrixPolynomials

noncomputable section

section SmoothHomogeneousPresentation
variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)

theorem generator_mem_cyclotomic_field {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ cyclotomic_coordinate_field_2 z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem derivation_zero_on_cyclotomic_field (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ cyclotomic_coordinate_field_2 z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem derivation_preserves_cyclotomic_field (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ cyclotomic_coordinate_field_2 z η) : ∀ x ∈ cyclotomic_coordinate_field_2 z η, d x ∈ cyclotomic_coordinate_field_2 z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem exists_relative_derivation (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (hk : ∀ x ∈ cyclotomic_coordinate_field_2 z η, d x = 0) :
    ∃ exists_continuous_polynomial_divided_difference : Derivation (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField CyclotomicBaseField, ⇑exists_continuous_polynomial_divided_difference = ⇑d := by
  let L : CyclotomicBaseField →ₗ[cyclotomic_coordinate_field_2 z η] CyclotomicBaseField :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem derivation_extension_of_generator_mem (w : Fin 10) (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (hk : ∀ x ∈ cyclotomic_coordinate_field_2 z η, d x ∈ cyclotomic_coordinate_field_2 z η)
    (hσ : d (η w) ∈ cyclotomic_coordinate_field_2 z η) : derivation_parameter_condition (κ := cyclotomic_coordinate_field_2 z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : cyclotomic_coordinate_field_2 z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ CyclotomicBaseField) j = (j : CyclotomicBaseField) from rfl]
  ring

theorem adjoin_next_cyclotomic_coordinate (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}).restrictScalars ℚ = cyclotomic_coordinate_field z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [cyclotomic_coordinate_field]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, exceptional_indices]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero CyclotomicBaseField] in
theorem derivation_shifts_valuation_bound (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ CyclotomicBaseField CyclotomicBaseField)
    (h : ∀ f : CyclotomicBaseField, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : CyclotomicBaseField), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (d f) := by
  intro k f hf
  unfold domain_vector_condition at *
  have h1 := le_trans hf (h f)
  cases transformed_vector_eigenvalue : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [transformed_vector_eigenvalue, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end SmoothHomogeneousPresentation

section Gen
variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem with_top_succ_le_of_lt {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem cyclotomic_uniformizer_estimate {z : ℕ} {η : Fin 10 → CyclotomicBaseField} {σ : CyclotomicBaseField} (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField)
    (h_loc_4065 : uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ CyclotomicBaseField c) = 0 := by
  intro c hc
  have := h_loc_4065.1 (algebraMap ℚ (cyclotomic_coordinate_field_2 z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem cyclotomic_valuation_at_index {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → CyclotomicBaseField} (hG : cyclotomic_coordinate_condition z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField)
    (h_loc_4065 : uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    domain_vector_condition nu 0 (aeval η p) := by
  have hQ := cyclotomic_uniformizer_estimate nu π h_loc_4065
  have hs : ∀ x ∈ cyclotomic_parameter_algebra z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact residue_matrix_condition_6.G.DedekindDomains_1.valuation_algebra_map_nonneg nu h_loc_4065.1 ⟨η j, generator_mem_cyclotomic_field z η h⟩
      · have : j = w := Fin.ext (by simp [exceptional_indices] at hj; omega)
        subst this; exact h_loc_4065.2.1
    | algebraMap c => exact residue_matrix_condition_6.G.DedekindDomains_1.valuation_algebra_map_nonneg nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, domain_vector_condition nu 0 (η i) := fun i => by
    simpa [domain_vector_condition] using residue_matrix_condition_6.G.DedekindDomains_1.valuation_nonneg_of_integral nu (cyclotomic_parameter_algebra z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ CyclotomicBaseField a = algebraMap ℚ CyclotomicBaseField (a : ℚ) by simp]
    exact domain_vector_rational nu hQ _
  | add p q hp hq => rw [map_add]; exact local_contribution_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using place_bound_const_mul nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → CyclotomicBaseField} (hG : cyclotomic_coordinate_condition z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem map_adjoint_polynomial (p : analytic_parameter_space_1 ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : analytic_parameter_space_1 ℤ) = 0 := by
      rw [show (C a : analytic_parameter_space_1 ℤ) = algebraMap ℤ (analytic_parameter_space_1 ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : analytic_parameter_space_1 ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : analytic_parameter_space_1 ℚ) = algebraMap ℚ (analytic_parameter_space_1 ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [derivation_variable]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem iterated_derivation_aeval_int_eq_rat (y : Fin 5 → CyclotomicBaseField) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : analytic_parameter_space_1 ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', map_adjoint_polynomial, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem cyclotomic_coordinate_series_identity (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (weighted_auxiliary_polynomial μ i)) / (μ.factorial : CyclotomicBaseField) =
      cyclotomic_coordinate_vector lam η i - ev (cyclotomic_coordinate_map lam η) (cyclotomic_polynomial_value lam η) μ (coordinate_power_series_1 (X i)) := by
  have hf : (μ.factorial : CyclotomicBaseField) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [weighted_auxiliary_polynomial, ev, coordinate_power_series_1, map_sub, map_mul, map_sum, map_pow, map_natCast, fin_five_int_polynomial_family, integral_coordinate_polynomial,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, cyclotomic_coordinate_vector, cyclotomic_coordinate_map, cyclotomic_polynomial_value]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have differentiable_matrix_germ : (j.factorial : CyclotomicBaseField) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' differentiable_matrix_germ, iterated_derivation_aeval_int_eq_rat, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem derivation_aeval_chain_rule_3 (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (η : Fin 10 → CyclotomicBaseField) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ CyclotomicBaseField a = algebraMap ℚ CyclotomicBaseField (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open residue_matrix_condition_6.M.PolynomialExpansion_11

theorem valued_extension_of_polynomial_condition (h_arg_4033 : residue_matrix_condition_6.E.cleared_derivative_degree_bound) (h_arg_3039 : residue_matrix_condition_6.E.differential_generators_derivation_shift) (h_arg_1803 : residue_matrix_condition_6.E.two_sided_valuation_bound) (h_arg_10808 : residue_matrix_condition_6.M.cyclotomic_coordinates_mem_differential_system) :
    residue_matrix_condition_6.M.valued_number_field_extension_property := by
  intro F _ _ y q h_loc_7876 h_lt_377 even_theta_relations_of_arithmetic_data z δ ξ lam mu m hδ hz hSt CyclotomicBaseField _ _ η d h_loc_7162 hr0 h_loc_16134 w hw h_loc_24226 i hi n n'
    hn hn' form_nonneg_of_mem nu π h_loc_4065 h_le_616
  by_contra H
  push_neg at H
  set Y := cyclotomic_coordinate_map lam η with h_le_8416
  set Q := cyclotomic_coordinate_vector lam η with h_loc_7783
  have hQ := cyclotomic_uniformizer_estimate nu π h_loc_4065
  have hO := cyclotomic_valuation_at_index h_loc_7162 w hw nu π h_loc_4065
  have hy : ∀ j, domain_vector_condition nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, domain_vector_condition nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → CyclotomicBaseField, aeval Z (tendsto_inv_pow_at_top_zero ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [tendsto_inv_pow_at_top_zero, weierstrass_coordinates, weierstrass_index_1] at h; linear_combination h
  have h_loc_23522 := hr Y hr0.1
  have hrq := hr Q hr0.2
  have eva_108 : ∀ Z : Fin 5 → CyclotomicBaseField, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z int_109
    exact ⟨fun h => by rw [h] at int_109; simp at int_109, fun h => by rw [h] at int_109; simp at int_109⟩
  have ht : domain_vector_condition nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := h_le_616
    have := with_top_succ_le_of_lt h0
    simpa [domain_vector_condition] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      domain_vector_condition nu ((valuation_degree_cutoff δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (valuation_degree_cutoff δ) (coordinate_power_series_1 (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [cyclotomic_coordinate_series_identity] at h1
    have h3 := local_bound_neg nu (with_top_succ_le_of_lt (k := ((valuation_degree_cutoff δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have h_le_3285 : ∀ x ∈ cyclotomic_coordinate_field_2 z η, d w x = 0 := derivation_zero_on_cyclotomic_field z η (d w) fun j hj => by
    rw [h_loc_16134 w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨exists_continuous_polynomial_divided_difference, h_diff_20⟩ := exists_relative_derivation z η (d w) h_le_3285
  have hσ1 : d w (η w) = 1 := by rw [h_loc_16134 w hwz w hwz, if_pos rfl]
  have trace_bound_of_entry_bounds : Transcendental (cyclotomic_coordinate_field_2 z η) (η w) :=
    residue_matrix_condition_6.M.PolynomialValuation_7.transcendental_of_nonzero_comparison exists_continuous_polynomial_divided_difference (by rw [h_diff_20, hσ1]; exact one_ne_zero)
  have galois_compatibility_of_surjective_hom := adjoin_next_cyclotomic_coordinate z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField := by
    have h := h_loc_7162.2.2.2.2.1; rw [← galois_compatibility_of_surjective_hom] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField ≤ lie_representation_of_adjoint_generation δ := by
    have h := h_loc_7162.2.2.2.2.2.1; rw [← galois_compatibility_of_surjective_hom] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField
  have noe_100 : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : CyclotomicBaseField), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ cyclotomic_coordinate_field_2 z η := fun l hl => by
      rw [h_loc_16134 j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ cyclotomic_coordinate_field_2 z η := by
      rw [h_loc_16134 j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact derivation_shifts_valuation_bound nu e ((d j).restrictScalars ℤ)
      (residue_matrix_condition_6.G.valuation_interfield_criterion (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField (η w) trace_bound_of_entry_bounds hfin nu π h_loc_4065 _
        (derivation_extension_of_generator_mem z η w (d j) (derivation_preserves_cyclotomic_field z η (d j) hgen) hσ))
  have analytic_norm_bound_eq : ∀ (Z : Fin 5 → F) (complexity_select_option : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (complexity_select_option j)) = Z j) →
      aeval Z (real_regularity_at ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (complexity_select_option j)) (real_regularity_at ℤ)) ≠ 0 := by
    intro Z complexity_select_option int_109 h_ne_zero_207 h0
    apply h_ne_zero_207
    have := transfer h_loc_7162 _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (complexity_select_option j))) = Z := funext int_109
    rwa [hf] at this
  have h_loc_5669 : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have h_loc_23255 : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have h_loc_25026 := analytic_norm_bound_eq y (Fin.castAdd 5) h_loc_5669 h_loc_7876.2
  have h_loc_15224 := analytic_norm_bound_eq q (Fin.natAdd 5) h_loc_23255 h_lt_377.2
  have h_ne_zero_1029 : aeval Y (real_regularity_at ℤ) ≠ 0 := by rw [aeval_bind₁] at h_loc_25026; exact h_loc_25026
  have h_ne_zero_1216 : aeval Q (real_regularity_at ℤ) ≠ 0 := by rw [aeval_bind₁] at h_loc_15224; exact h_loc_15224
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply even_theta_relations_of_arithmetic_data
    have := transfer h_loc_7162 (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, h_loc_5669, h_loc_23255] at this; exact this
  have hΔ : aeval η (ten_input_auxiliary_polynomial z m) ≠ 0 := by
    intro h0
    have := transfer h_loc_7162 _ h0
    simp only [ten_input_auxiliary_polynomial, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [selected_indices_1] using hj)).2 hj0
  have h_ne_zero_489 : eva_110 z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ h_ne_zero_1029) h_ne_zero_1216
  obtain ⟨padic_value_prime_zpow, hnl, -⟩ := residue_matrix_condition_6.M.exists_unique_derivation_coefficients CyclotomicBaseField (d w) Y h_ne_zero_1029
  have hC := h_arg_3039 F CyclotomicBaseField z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 h_loc_7162 h_ne_zero_489
  have residue_set_add_bound : ∀ k φ ψ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → ψ ∈ DifferentialGeneratingSystem z δ lam m η k → φ + ψ ∈ DifferentialGeneratingSystem z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have h_mem_82 : ∀ k φ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → -φ ∈ DifferentialGeneratingSystem z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have finite_of_comp_injective : ∀ k φ ψ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → ψ ∈ DifferentialGeneratingSystem z δ lam m η k → φ - ψ ∈ DifferentialGeneratingSystem z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact residue_set_add_bound k _ _ h1 (h_mem_82 k _ h2)
  have h_loc_9817 : ∀ k, (0 : CyclotomicBaseField) ∈ DifferentialGeneratingSystem z δ lam m η k := fun k => (hC.1 k).1
  have complex_point_set_mono : ∀ k k' φ, k ≤ k' → φ ∈ DifferentialGeneratingSystem z δ lam m η k → φ ∈ DifferentialGeneratingSystem z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have exists_leibniz_correction : ∀ k k' k'' φ ψ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → ψ ∈ DifferentialGeneratingSystem z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ DifferentialGeneratingSystem z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => complex_point_set_mono _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have h_mem_1306 : ∀ k φ, φ ∈ DifferentialGeneratingSystem z δ lam m η k → exists_continuous_polynomial_divided_difference φ ∈ DifferentialGeneratingSystem z δ lam m η (k + 2) := fun k φ h => by
    rw [h_diff_20]; exact hC.2.2.2 (d w) w hwz (h_loc_16134 w hwz) k φ h
  have h_loc_19853 : ∀ (c : ℚ) k, algebraMap ℚ CyclotomicBaseField c ∈ DifferentialGeneratingSystem z δ lam m η k := fun c k =>
    complex_point_set_mono 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have h_le_5226 : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have h_le_6032 : (real_regularity_at ℤ).totalDegree ≤ 3 := by
    unfold real_regularity_at weierstrass_coordinates_1 weierstrass_index_2; exact le_trans (exists_integral_sub_error (twisted_derivation_pow_succ 3 (deriv_coordinate_ratio _)) (twisted_derivation_pow_succ 2 (deriv_coordinate_ratio _))) (by norm_num)
  have h_le_6955 : (ten_input_auxiliary_polynomial z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((residue_matrix_condition_6.E.PolynomialChart.total_degree_pderiv_le_of_le_succ j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [selected_indices_1] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (real_regularity_at ℤ)).totalDegree ≤ 3 :=
    (total_degree_bind_linear_le_1 _ (fun j => h_le_5226 _) _).trans h_le_6032
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (real_regularity_at ℤ)).totalDegree ≤ 3 :=
    (total_degree_bind_linear_le_1 _ (fun j => h_le_5226 _) _).trans h_le_6032
  set h_loc_13351 := ten_input_auxiliary_polynomial z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (real_regularity_at ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (real_regularity_at ℤ) with h_arg_2054
  have h_loc_9655 : aeval η h_loc_13351 = eva_110 z lam m η := by
    simp only [h_arg_2054, map_mul, aeval_bind₁, eva_110]; rfl
  have h_le_4287 : h_loc_13351.totalDegree ≤ 10 * δ + 6 := (derivation_bound_of_indicator_decomposition (derivation_bound_of_indicator_decomposition h_le_6955 hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ DifferentialGeneratingSystem z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * h_loc_13351), (matrix_entry_bound_of_scaled_inverse _ _).trans ((derivation_bound_of_indicator_decomposition hp h_le_4287).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, h_loc_9655, pow_one, mul_div_assoc, div_self h_ne_zero_489, mul_one]
  have h_le_6454 : Y 1 ∈ DifferentialGeneratingSystem z δ lam m η 1 := fint _ ((h_le_5226 _).trans (by omega))
  have h_loc_3705 : Q 1 ∈ DifferentialGeneratingSystem z δ lam m η 1 := fint _ ((h_le_5226 _).trans (by omega))
  have mem_base_of_mem_dvr_localizations : Q 0 - Y 0 ∈ DifferentialGeneratingSystem z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((exists_integral_sub_error (h_le_5226 _) (h_le_5226 _)).trans (by omega))
    rwa [map_sub] at this
  have h_mem_1574 : aeval Q (real_regularity_at ℤ) ∈ DifferentialGeneratingSystem z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using h_arg_4033 F CyclotomicBaseField z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 h_loc_7162 hΔ hwz (h_loc_16134 w hwz)
  have has_deriv_at_radial_eval : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → exists_continuous_polynomial_divided_difference (aeval η p) ∈ DifferentialGeneratingSystem z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (real_regularity_at ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (real_regularity_at ℤ)), ?_, ?_⟩
    · refine (derivation_bound_of_indicator_decomposition ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        derivation_bound_of_indicator_decomposition ((matrix_entry_bound_of_scaled_inverse _ _).trans ((residue_matrix_condition_6.E.PolynomialChart.total_degree_pderiv_le_of_le_succ j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((matrix_entry_bound_of_scaled_inverse _ _).trans (derivation_bound_of_indicator_decomposition hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff h_ne_zero_489, ← h_loc_9655, h_diff_20, derivation_aeval_chain_rule_3]
      simp only [h_arg_2054, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have h_mem_1194 : exists_continuous_polynomial_divided_difference (Y 0) ∈ DifferentialGeneratingSystem z δ lam m η 1 := has_deriv_at_radial_eval _ (h_le_5226 _)
  have h_mem_447 : exists_continuous_polynomial_divided_difference (Q 0) ∈ DifferentialGeneratingSystem z δ lam m η 1 := has_deriv_at_radial_eval _ (h_le_5226 _)
  have hBK : ∀ Z : Fin 5 → CyclotomicBaseField, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ DifferentialGeneratingSystem z δ lam m η 1 →
      ∀ a b, parameter_matrix_3 (Z 0) a b ∈ DifferentialGeneratingSystem z δ lam m η 1 := by
    intro Z int_109 map_zeta_ratio a b
    rw [← aeval_ternary_matrix nu hQ int_109]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination int_109 / 2
    have h2 : (2 : CyclotomicBaseField) ∈ DifferentialGeneratingSystem z δ lam m η 0 := by simpa using h_loc_19853 2 0
    have hh : (2⁻¹ : CyclotomicBaseField) ∈ DifferentialGeneratingSystem z δ lam m η 1 := by simpa using h_loc_19853 2⁻¹ 1
    have h1 : (1 : CyclotomicBaseField) ∈ DifferentialGeneratingSystem z δ lam m η 1 := by simpa using h_loc_19853 1 1
    fin_cases a <;> fin_cases b <;> simp [ternary_matrix, ternary_matrix_1, weierstrass_index_1, weierstrass_coordinate_data, weierstrass_coordinates, hc] <;>
      (first | exact h_loc_9817 1 | exact map_zeta_ratio | exact h_mem_82 1 _ hh | exact h_mem_82 1 _ h1 |
        exact exists_leibniz_correction 0 1 1 _ _ h2 map_zeta_ratio (by norm_num))
  have h_loc_8880 := hBK Y h_loc_23522 h_le_6454
  have h_loc_10351 := hBK Q hrq h_loc_3705
  have hnab : ∀ Z : Fin 5 → CyclotomicBaseField, (∀ a b, parameter_matrix_3 (Z 0) a b ∈ DifferentialGeneratingSystem z δ lam m η 1) → exists_continuous_polynomial_divided_difference (Z 0) ∈ DifferentialGeneratingSystem z δ lam m η 1 →
      ∀ k (v : Fin 3 → CyclotomicBaseField), (∀ r, v r ∈ DifferentialGeneratingSystem z δ lam m η k) → ∀ r, derivation_triple exists_continuous_polynomial_divided_difference (Z 0) v r ∈ DifferentialGeneratingSystem z δ lam m η (k + 2) := by
    intro Z hB has_matrix_derivative_at_ratio k v wed_100 r
    simp only [derivation_triple, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine finite_of_comp_injective _ _ _ (h_mem_1306 k _ (wed_100 r)) (exists_leibniz_correction 1 (k + 1) _ _ _ has_matrix_derivative_at_ratio (residue_set_add_bound _ _ _ (residue_set_add_bound _ _ _
      (exists_leibniz_correction 1 k _ _ _ (hB r 0) (wed_100 0) (by omega)) (exists_leibniz_correction 1 k _ _ _ (hB r 1) (wed_100 1) (by omega)))
      (exists_leibniz_correction 1 k _ _ _ (hB r 2) (wed_100 2) (by omega))) (by omega))
  have h_loc_20710 : ∀ (M : Matrix (Fin 3) (Fin 3) CyclotomicBaseField) (com_109 shifted_commutator_sandwich_eq_zero mul_106 : ℕ), (∀ a, M a 0 ∈ DifferentialGeneratingSystem z δ lam m η com_109) →
      (∀ a, M a 1 ∈ DifferentialGeneratingSystem z δ lam m η shifted_commutator_sandwich_eq_zero) → (∀ a, M a 2 ∈ DifferentialGeneratingSystem z δ lam m η mul_106) →
      M.det ∈ DifferentialGeneratingSystem z δ lam m η (com_109 + shifted_commutator_sandwich_eq_zero + mul_106) := by
    intro M com_109 shifted_commutator_sandwich_eq_zero mul_106 h0 h1 h2
    have matrix_submodule_bound_combined : ∀ (x y u : CyclotomicBaseField) (mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq : ℕ), x ∈ DifferentialGeneratingSystem z δ lam m η mem_level_three_of_related → y ∈ DifferentialGeneratingSystem z δ lam m η analytic_growth_bound_of_local_estimates →
        u ∈ DifferentialGeneratingSystem z δ lam m η dot_product_ad_eq → mem_level_three_of_related + analytic_growth_bound_of_local_estimates + dot_product_ad_eq = com_109 + shifted_commutator_sandwich_eq_zero + mul_106 → x * y * u ∈ DifferentialGeneratingSystem z δ lam m η (com_109 + shifted_commutator_sandwich_eq_zero + mul_106) :=
      fun x y u mem_level_three_of_related analytic_growth_bound_of_local_estimates dot_product_ad_eq hx hy hu he => exists_leibniz_correction (mem_level_three_of_related + analytic_growth_bound_of_local_estimates) dot_product_ad_eq _ _ _ (exists_leibniz_correction mem_level_three_of_related analytic_growth_bound_of_local_estimates _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine finite_of_comp_injective _ _ _ (residue_set_add_bound _ _ _ (residue_set_add_bound _ _ _ (finite_of_comp_injective _ _ _ (finite_of_comp_injective _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact matrix_submodule_bound_combined _ _ _ com_109 shifted_commutator_sandwich_eq_zero mul_106 (h0 0) (h1 1) (h2 2) rfl
    · exact matrix_submodule_bound_combined _ _ _ com_109 mul_106 shifted_commutator_sandwich_eq_zero (h0 0) (h2 1) (h1 2) (by omega)
    · exact matrix_submodule_bound_combined _ _ _ shifted_commutator_sandwich_eq_zero com_109 mul_106 (h1 0) (h0 1) (h2 2) (by omega)
    · exact matrix_submodule_bound_combined _ _ _ shifted_commutator_sandwich_eq_zero mul_106 com_109 (h1 0) (h2 1) (h0 2) (by omega)
    · exact matrix_submodule_bound_combined _ _ _ mul_106 com_109 shifted_commutator_sandwich_eq_zero (h2 0) (h0 1) (h1 2) (by omega)
    · exact matrix_submodule_bound_combined _ _ _ mul_106 shifted_commutator_sandwich_eq_zero com_109 (h2 0) (h1 1) (h0 2) (by omega)
  have h_loc_12930 := h_arg_10808 F (coordinate_combination y q) z δ ξ lam mu m CyclotomicBaseField η (d i) i hδ hSt h_loc_7162 h_ne_zero_489 hi (h_loc_16134 i hi)
  have h_loc_12245 : ∀ r, n r ∈ DifferentialGeneratingSystem z δ lam m η 1 := h_loc_12930.1 n hn
  have h_loc_9492 : ∀ r, n' r ∈ DifferentialGeneratingSystem z δ lam m η 1 := h_loc_12930.2 n' hn'
  have c1 := hnab Y h_loc_8880 h_mem_1194 1 n h_loc_12245
  have c2 := hnab Y h_loc_8880 h_mem_1194 _ _ c1
  have curve_point_vanishing_of_fiber_hypotheses := hnab Y h_loc_8880 h_mem_1194 _ _ c2
  have h_loc_7735 := hnab Q h_loc_10351 h_mem_447 1 n' h_loc_9492
  have h_loc_22604 := hnab Q h_loc_10351 h_mem_447 _ _ h_loc_7735
  have h_loc_17425 := hnab Q h_loc_10351 h_mem_447 _ _ h_loc_22604
  have h_mem_1096 : (derivation_matrix_1 exists_continuous_polynomial_divided_difference (Y 0) n).det ∈ DifferentialGeneratingSystem z δ lam m η 9 :=
    h_loc_20710 _ 1 3 5 (fun a => by simpa [derivation_matrix_1] using h_loc_12245 a) (fun a => by simpa [derivation_matrix_1] using c1 a)
      (fun a => by simpa [derivation_matrix_1] using c2 a)
  have h_loc_21486 : ∀ r, ((derivation_matrix_1 exists_continuous_polynomial_divided_difference (Y 0) n).det • derivation_triple exists_continuous_polynomial_divided_difference (Q 0) (derivation_triple exists_continuous_polynomial_divided_difference (Q 0) (derivation_triple exists_continuous_polynomial_divided_difference (Q 0) n')) -
      (derivation_matrix_1 exists_continuous_polynomial_divided_difference (Q 0) n').mulVec ((derivation_matrix_1 exists_continuous_polynomial_divided_difference (Y 0) n).adjugate.mulVec
        (derivation_triple exists_continuous_polynomial_divided_difference (Y 0) (derivation_triple exists_continuous_polynomial_divided_difference (Y 0) (derivation_triple exists_continuous_polynomial_divided_difference (Y 0) n))))) r ∈ DifferentialGeneratingSystem z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine finite_of_comp_injective _ _ _ (exists_leibniz_correction 9 7 _ _ _ h_mem_1096 (h_loc_17425 r) le_rfl) (residue_set_add_bound _ _ _ (residue_set_add_bound _ _ _ ?_ ?_) ?_)
    · refine exists_leibniz_correction 1 15 _ _ _ (by simpa [derivation_matrix_1] using h_loc_9492 r) (h_loc_20710 _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, derivation_matrix_1] <;> first | exact curve_point_vanishing_of_fiber_hypotheses a | exact c1 a | exact c2 a
    · refine exists_leibniz_correction 3 13 _ _ _ (by simpa [derivation_matrix_1] using h_loc_7735 r) (h_loc_20710 _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, derivation_matrix_1] <;> first | exact curve_point_vanishing_of_fiber_hypotheses a | exact h_loc_12245 a | exact c2 a
    · refine exists_leibniz_correction 5 11 _ _ _ (by simpa [derivation_matrix_1] using h_loc_22604 r) (h_loc_20710 _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, derivation_matrix_1] <;> first | exact curve_point_vanishing_of_fiber_hypotheses a | exact h_loc_12245 a | exact c1 a
  have hε := h_arg_1803 F CyclotomicBaseField z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 h_loc_7162 h_ne_zero_489 nu π h_loc_4065
  have h_le_6587 : ∀ φ (k : ℕ), φ ∈ DifferentialGeneratingSystem z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(twenty_seventh_power_bound δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((twenty_seventh_power_bound δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk eva_108 => hε φ (complex_point_set_mono k 20 φ hk h) eva_108
  have hnb : ∀ r, domain_vector_condition nu (-((twenty_seventh_power_bound δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact local_rank_bound_of_over nu _
    · exact (h_le_6587 _ 1 (h_loc_12245 r) (by norm_num) h0).1
  have h_loc_4613 : SmoothHomogeneousPresentation (η w) exists_continuous_polynomial_divided_difference (Y 0) := ⟨trace_bound_of_entry_bounds, hfin, by rw [h_diff_20]; exact h_loc_24226, (eva_108 Y h_loc_23522).1, (eva_108 Y h_loc_23522).2⟩
  have h_loc_2247 := residue_matrix_condition_6.M.modular_analytic_index (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField (η w) exists_continuous_polynomial_divided_difference (Y 0) h_loc_4613 n form_nonneg_of_mem
  have h_loc_3342 : aeval Q (real_regularity_at ℚ) = aeval Q (real_regularity_at ℤ) := by simp [real_regularity_at, weierstrass_coordinates_1, weierstrass_index_2]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have h_le_190 : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine domain_vector_comparison nu hQ exists_continuous_polynomial_divided_difference π h_loc_4065.2.2 hy hq ht h_loc_23522 hrq (valuation_degree_cutoff δ) ?_ hg (d i) (d w) h_diff_20.symm e (twenty_seventh_power_bound δ)
    (twenty_seventh_power_bound δ) (twenty_seventh_power_bound δ) (twenty_seventh_power_bound δ) (twenty_seventh_power_bound δ) (noe_100 i hi) (noe_100 w hwz) n n' padic_value_prime_zpow hn hn' hnl hnb ?_ ?_ h_loc_2247
    ?_ ?_ ?_ ?_
  · unfold valuation_degree_cutoff; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [h_loc_3342]; exact_mod_cast (h_le_6587 _ 1 h_mem_1574 (by norm_num) h_ne_zero_1216).2
  · exact_mod_cast (h_le_6587 _ 1 mem_base_of_mem_dvr_localizations (by norm_num) htne).2
  · exact_mod_cast (h_le_6587 _ 9 h_mem_1096 (by norm_num) h_loc_2247).2
  · intro r h_loc_8684; exact_mod_cast (h_le_6587 _ 16 (h_loc_21486 r) (by norm_num) h_loc_8684).2
  · intro Ψ hΨ
    exact residue_matrix_condition_6.M.modular_lie_word_functionals (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField (η w) exists_continuous_polynomial_divided_difference (Y 0) (Q 0) h_loc_4613 (eva_108 Q hrq).1 (eva_108 Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold valuation_degree_cutoff twenty_seventh_power_bound; linarith

end Main

end

end residue_matrix_condition_6.M.CoefficientValuation_1
