module
public import P.MemIffSupportWeightLe_M28137
public import Q.ExistsBoundedDegreeRename_M62093

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def eigenvalue_valuation_eq_of_integral_left_mul (v : RelationTerm fun _ : Fin d => n) : MultivariatePolynomial_2.V d := v.1

theorem relation_term_map_injective_1 : Function.Injective (eigenvalue_valuation_eq_of_integral_left_mul : RelationTerm (fun _ : Fin d => n) → MultivariatePolynomial_2.V d) := Subtype.val_injective

theorem univ_coefficient_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

theorem weight_map_domain_2 (a : Mat_100 fun _ : Fin d => n) :
    (Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain eigenvalue_valuation_eq_of_integral_left_mul) : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := weight_mul_prime_eq (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain eigenvalue_valuation_eq_of_integral_left_mul) = Finsupp.weight (weighted_monomial_index p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj relation_term_map_injective_1]
    simp [weighted_monomial_index, MultivariatePolynomial_2.vector_weight_1, eigenvalue_valuation_eq_of_integral_left_mul]
  rw [e, ← mul_div_assoc, ← univ_coefficient_eq_one, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem exists_support_preimage_of_rename_1 {Q : Pol_101 K fun _ : Fin d => n} {b : MultivariatePolynomial_2.V d →₀ ℕ} (hb : b ∈ (rename eigenvalue_valuation_eq_of_integral_left_mul Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain eigenvalue_valuation_eq_of_integral_left_mul := by
  classical
  rw [support_rename_of_injective relation_term_map_injective_1, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem renamed_polynomial_weight_bound {N : ℝ} {Q : Pol_101 K fun _ : Fin d => n} (hQ : Q ∈ weight_filtration_1 p _ K 1 N) :
    MultivariatePolynomial_2.weighted_polynomial_relation_1 (MultivariatePolynomial_2.vector_weight_1 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename eigenvalue_valuation_eq_of_integral_left_mul Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 hb
  refine Nat.le_floor ?_
  rw [weight_map_domain_2]
  exact mul_le_mul_of_nonneg_right (mem_iff_support_weight_le.1 hQ a ha) (by positivity)

theorem weighted_degree_rename_bound {θ : ℝ} (hθ : 0 < θ) {Q : Pol_101 K fun _ : Fin d => n} (hQ : Q ∈ weighted_polynomial_space p _ K 1 θ) :
    MultivariatePolynomial_2.le_support_weight (MultivariatePolynomial_2.vector_weight_1 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename eigenvalue_valuation_eq_of_integral_left_mul Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [weight_map_domain_2]
  exact mul_lt_mul_of_pos_right (mem_weight_submodule_iff.1 hQ a ha) (by positivity)

theorem rename_mem_supported (Q : Pol_101 K fun _ : Fin d => n) :
    rename eigenvalue_valuation_eq_of_integral_left_mul Q ∈ supported K {v : MultivariatePolynomial_2.V d | MultivariatePolynomial_2.polynomial_vector_degree v < n * d} := by
  classical
  rw [mem_supported]
  intro v wed_100
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename eigenvalue_valuation_eq_of_integral_left_mul Q (Finset.mem_coe.1 wed_100))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem rename_commutes_with_substitution (z : WittCoordinateLift p (Fin d) K) (Q : Pol_101 K fun _ : Fin d => n) :
    MultivariatePolynomial_2.trans z (rename eigenvalue_valuation_eq_of_integral_left_mul Q) = rename eigenvalue_valuation_eq_of_integral_left_mul (trdeg_of_independent_coordinate_polynomials _ K z Q) := by
  have e : MultivariatePolynomial_2.trans z (rename eigenvalue_valuation_eq_of_integral_left_mul Q) =
      ev K (fun _ : Fin d => n) (fun i => MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations p K (MvPolynomial (MultivariatePolynomial_2.V d) K) (z i) + MultivariatePolynomial_2.exists_universal_support_polynomial p K i) Q := by
    rw [MultivariatePolynomial_2.trans, MultivariatePolynomial_2.ev, aeval_rename]
    rfl
  rw [e, trdeg_of_independent_coordinate_polynomials, map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
  rw [WittCoordinateLift.witt_lift_map_add, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [WittCoordinateLift.map, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) eigenvalue_valuation_eq_of_integral_left_mul (⟨(i, j), j.2⟩ : RelationTerm fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, WittCoordinateLift.map, exists_universal_support_polynomial, MultivariatePolynomial_2.exists_universal_support_polynomial, j.2, eigenvalue_valuation_eq_of_integral_left_mul]

omit [Fact p.Prime] in
theorem lar_100 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem eq_zero_of_grid_vanishing (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Pol_101 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := MultivariatePolynomial_2.polynomial_bound_of_scaling (n * d) M
  refine ⟨D, fun p _ h_loc_6066 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_ne_zero_368
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_mem_1729 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_loc_4279, h_loc_1925⟩ := hD (MultivariatePolynomial_2.vector_weight_scaling (p := p) (n := d) (k := K)) (rename eigenvalue_valuation_eq_of_integral_left_mul Q) _ _
    (fun h => h_ne_zero_368 (rename_injective eigenvalue_valuation_eq_of_integral_left_mul relation_term_map_injective_1 (by simpa using h))) (rename_mem_supported Q) (renamed_polynomial_weight_bound hQ)
    (Nat.succ_pos _) h_mem_1729
  obtain ⟨H₀, rfl, exists_weighted_homogeneous_monic_relation⟩ := MultivariatePolynomial_2.PolynomialCoefficients_10.exists_bounded_degree_rename h_loc_6066 h_loc_4279
  refine hH ?_
  rw [lar_100 h_loc_6066 exists_weighted_homogeneous_monic_relation fun ω h => ?_, map_zero]
  have h2 := h_loc_1925 (MultivariatePolynomial_2.trans (integer_witt_lift p K ω)) (MultivariatePolynomial_2.translation_indicator_decomposition _) (MultivariatePolynomial_2.shift_translation_compatible _) (by
    rw [rename_commutes_with_substitution]
    exact weighted_degree_rename_bound hθ (hω ω h))
  rw [MultivariatePolynomial_2.constant_coeff_translation, MultivariatePolynomial_2.ev, aeval_rename] at h2
  simpa [Function.comp_def, integer_witt_lift_coeff_zero, aeval_eq_eval] using h2

end Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property
