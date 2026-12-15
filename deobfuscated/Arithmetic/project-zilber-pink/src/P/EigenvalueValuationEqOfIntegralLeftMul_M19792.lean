module
public import P.MemIffSupportWeightLe_M28137
public import Q.ExistsBoundedDegreeRename_M62093

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def eigenvalue_valuation_eq_of_integral_left_mul (v : RelationTerm fun _ : Fin d => n) : MultivariatePolynomial_2.V d := v.1

theorem relation_term_map_injective_1 : Function.Injective (eigenvalue_valuation_eq_of_integral_left_mul : RelationTerm (fun _ : Fin d => n) → MultivariatePolynomial_2.V d) :=
  fun _ _ h => Subtype.ext h

theorem univ_coefficient_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem weight_map_domain_2 (a : Mat_100 fun _ : Fin d => n) :
    (Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain eigenvalue_valuation_eq_of_integral_left_mul) : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain eigenvalue_valuation_eq_of_integral_left_mul) =
      Finsupp.weight (weighted_monomial_index p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [weighted_monomial_index, Finset.mem_univ, if_true, Nat.sub_self, add_zero, MultivariatePolynomial_2.vector_weight_1, eigenvalue_valuation_eq_of_integral_left_mul]
  have h := weight_mul_prime_eq (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [univ_coefficient_eq_one] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem exists_support_preimage_of_rename_1 {Q : Pol_101 K fun _ : Fin d => n} {b : MultivariatePolynomial_2.V d →₀ ℕ}
    (hb : b ∈ (rename eigenvalue_valuation_eq_of_integral_left_mul Q).support) : ∃ a ∈ Q.support, b = a.mapDomain eigenvalue_valuation_eq_of_integral_left_mul := by
  classical
  rw [support_rename_of_injective relation_term_map_injective_1] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem renamed_polynomial_weight_bound {N : ℝ} {Q : Pol_101 K fun _ : Fin d => n} (hQ : Q ∈ weight_filtration_1 p _ K 1 N) :
    MultivariatePolynomial_2.weighted_polynomial_relation_1 (MultivariatePolynomial_2.vector_weight_1 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename eigenvalue_valuation_eq_of_integral_left_mul Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 hb
  apply Nat.le_floor
  rw [weight_map_domain_2]
  gcongr
  exact mem_iff_support_weight_le.1 hQ a ha

theorem weighted_degree_rename_bound {θ : ℝ} (hθ : 0 < θ) {Q : Pol_101 K fun _ : Fin d => n} (hQ : Q ∈ weighted_polynomial_space p _ K 1 θ) :
    MultivariatePolynomial_2.le_support_weight (MultivariatePolynomial_2.vector_weight_1 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename eigenvalue_valuation_eq_of_integral_left_mul Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), weight_map_domain_2]
  gcongr
  exact mem_weight_submodule_iff.1 hQ a ha

theorem rename_mem_supported (Q : Pol_101 K fun _ : Fin d => n) :
    rename eigenvalue_valuation_eq_of_integral_left_mul Q ∈ supported K {v : MultivariatePolynomial_2.V d | MultivariatePolynomial_2.polynomial_vector_degree v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename eigenvalue_valuation_eq_of_integral_left_mul Q)).trans ?_
  intro v wed_100
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 wed_100)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem rename_commutes_with_substitution (z : WittCoordinateLift p (Fin d) K) (Q : Pol_101 K fun _ : Fin d => n) :
    MultivariatePolynomial_2.trans z (rename eigenvalue_valuation_eq_of_integral_left_mul Q) = rename eigenvalue_valuation_eq_of_integral_left_mul (trdeg_of_independent_coordinate_polynomials _ K z Q) := by
  rw [trdeg_of_independent_coordinate_polynomials, map_coordinate_eval, MultivariatePolynomial_2.trans, MultivariatePolynomial_2.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations p K _ (z i) + MultivariatePolynomial_2.exists_universal_support_polynomial p K i) Q = _
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
  rw [WittCoordinateLift.witt_lift_map_add, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [WittCoordinateLift.map, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, WittCoordinateLift.map, exists_universal_support_polynomial, MultivariatePolynomial_2.exists_universal_support_polynomial, j.2, eigenvalue_valuation_eq_of_integral_left_mul]
    exact (rename_X (R := K) eigenvalue_valuation_eq_of_integral_left_mul (⟨(i, j), j.2⟩ : RelationTerm fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem lar_100 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem eq_zero_of_grid_vanishing (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Pol_101 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := MultivariatePolynomial_2.polynomial_bound_of_scaling (n * d) M
  refine ⟨B, fun p _ h_loc_19980 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_ne_zero_368
  have h_mem_1729 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have h_loc_16921 : rename eigenvalue_valuation_eq_of_integral_left_mul Q ≠ 0 := fun h =>
    h_ne_zero_368 (rename_injective eigenvalue_valuation_eq_of_integral_left_mul relation_term_map_injective_1 (h.trans (map_zero _).symm))
  obtain ⟨H, h_ne_zero_173, h_loc_4279, h_loc_1925⟩ := hB (MultivariatePolynomial_2.vector_weight_scaling (p := p) (n := d) (k := K)) (rename eigenvalue_valuation_eq_of_integral_left_mul Q) _ _
    h_loc_16921 (rename_mem_supported Q) (renamed_polynomial_weight_bound hQ) (Nat.succ_pos _) h_mem_1729
  obtain ⟨H₀, rfl, exists_weighted_homogeneous_monic_relation⟩ := MultivariatePolynomial_2.PolynomialCoefficients_10.exists_bounded_degree_rename h_loc_19980 h_loc_4279
  apply h_ne_zero_173
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine lar_100 h_loc_19980 exists_weighted_homogeneous_monic_relation fun ω h_arg_12850 => ?_
  have key := h_loc_1925 (MultivariatePolynomial_2.trans (integer_witt_lift p K ω)) (MultivariatePolynomial_2.translation_indicator_decomposition _) (MultivariatePolynomial_2.shift_translation_compatible _) (by
    rw [rename_commutes_with_substitution]
    exact weighted_degree_rename_bound hθ (hω ω h_arg_12850))
  rw [MultivariatePolynomial_2.constant_coeff_translation, MultivariatePolynomial_2.ev, aeval_rename] at key
  simpa [Function.comp_def, integer_witt_lift_coeff_zero, aeval_eq_eval] using key

end Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property
