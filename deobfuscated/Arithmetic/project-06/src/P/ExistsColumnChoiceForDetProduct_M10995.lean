module
public import P.PartialDerivativeRelations_M81788

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace PrimeValuations.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem diagonal_exponent_le_add_one {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem mem_image_iff_mul_vec_mem {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem is_unit_nat_cast_of_inv_mem {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (diagonal_exponent_le_add_one (natCast_mem O n)) (by
    have := diagonal_exponent_le_add_one h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem valuation_comparison_of_transcendental (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨is_unit_nat_cast_of_inv_mem (n := 2) (by simp) (inverses_mem_of_product_inverse h).1, is_unit_nat_cast_of_inv_mem (n := 3) (by simp) (inverses_mem_of_product_inverse h).2.1,
    is_unit_nat_cast_of_inv_mem (Fact.out : p.Prime).ne_zero (inverses_mem_of_product_inverse h).2.2⟩
theorem c_six_mem_of_c_four_mem {P : DifferentialGeneratingSystem} (c : P.c₄ ∈ O) : P.c₆ ∈ O := mem_of_pow_mem_2 (n := 2) (by simp) (by
  rw [← discriminant_sub_eq_square, combine_residue_coordinates_with_add_hom]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem invariant_form_mem (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : modular_discriminant τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : invariant_form_matrix p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := exists_differential_system τ
  have c := mem_of_pow_mem_2 (n := 3) (by simp) (combine_residue_coordinates_with_add_hom P ▸ c)
  rw [recover_coordinates_by_evaluation]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (c_six_mem_of_c_four_mem c)) (torsion_x_mem_valuation_subring h c ha)
theorem valuation_twelve_mul_prime (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, valuation_comparison_of_transcendental h, mul_one]

theorem valuation_bound_of_det_ne_zero (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : DifferentialGeneratingSystem} (integer_ring_criterion_of_saturation : O.valuation P.c₄ = 1)
    (valuation_extension_of_approximation : O.valuation P.c₆ = 1) {τ : ℍ} (hj : modular_discriminant τ ∈ O) {N : residue_ring_mod_nat p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (invariant_form_matrix p (N *ᵥ a) τ - invariant_form_matrix p a P.τ ^ l) ≤ ε) :
    O.valuation (modular_discriminant τ - modular_discriminant P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (diagonal_exponent_le_add_one c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have matrix_difference_condition : modular_discriminant P.τ ∈ O := combine_residue_coordinates_with_add_hom P ▸ pow_mem (mem_image_iff_mul_vec_mem integer_ring_criterion_of_saturation.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, invariant_form_mem h hj (nz ha)⟩ = f ⟨_, invariant_form_mem h matrix_difference_condition ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), CanonicalAnticommutationRelations p (f ⟨_, matrix_difference_condition⟩) (f ⟨_, invariant_form_mem h matrix_difference_condition h1⟩)
      (f ⟨_, invariant_form_mem h matrix_difference_condition h2⟩) (f ⟨_, invariant_form_mem h matrix_difference_condition h3⟩) (f ⟨_, invariant_form_mem h matrix_difference_condition h4⟩) ∧ CanonicalAnticommutationRelations p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, invariant_form_mem h matrix_difference_condition h1⟩) (f ⟨_, invariant_form_mem h matrix_difference_condition h2⟩) (f ⟨_, invariant_form_mem h matrix_difference_condition h3⟩) (f ⟨_, invariant_form_mem h matrix_difference_condition h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨CanonicalAnticommutationRelations.map f (Subtype.ext (partial_derivative_relations _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := partial_derivative_relations τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact CanonicalAnticommutationRelations.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (weierstrass_unit_comparison r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := coordinate_difference_not_nonunit h (mem_image_iff_mul_vec_mem integer_ring_criterion_of_saturation.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (diagonal_exponent_le_add_one (sub_mem (torsion_x_mem_valuation_subring h (mem_image_iff_mul_vec_mem integer_ring_criterion_of_saturation.le) (n 1 (by simp))) (torsion_x_mem_valuation_subring h (mem_image_iff_mul_vec_mem integer_ring_criterion_of_saturation.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, invariant_form_mem h matrix_difference_condition (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, invariant_form_mem h matrix_difference_condition (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, matrix_difference_condition⟩ * (⟨_, matrix_difference_condition⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (invariant_form_matrix p _ _ - invariant_form_matrix p _ _) * (modular_discriminant _ * (modular_discriminant _ - 1728))) = 1
    rw [discriminant_sub_eq_square, combine_residue_coordinates_with_add_hom, recover_coordinates_by_evaluation, recover_coordinates_by_evaluation, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, valuation_comparison_of_transcendental h, integer_ring_criterion_of_saturation, valuation_extension_of_approximation, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem valuation_tower_membership {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem valuation_comparison_of_linear_forms {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (exi_122 : b ≠ 0) (ha : a ^ 3 = modular_discriminant τ) (hb : b ^ 2 = modular_discriminant τ - 1728) :
    ∃ Q : DifferentialGeneratingSystem, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := exists_differential_system τ
  rw [discriminant_sub_eq_square] at hb
  rw [combine_residue_coordinates_with_add_hom] at ha
  have u := generator_u_ne_zero P
  have finite_prime_condition_of_max_valuation_diff : upper_half_plane_function P.τ = P.c₄ * P.u ^ 2 := by simp only [DifferentialGeneratingSystem.c₄]; field_simp
  have eval_zero_combination_eq_sq : upper_half_plane_function_1 P.τ = P.c₆ * P.u ^ 3 := by simp only [DifferentialGeneratingSystem.c₆]; field_simp
  have eight_mul_sq_le_add_three_cube : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have triple_mul_le_cube : P.c₆ ≠ 0 := fun z => exi_122 (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.scaled_ball_mean_le_integral]; field_simp; grind
  · rw [DifferentialGeneratingSystem.c₄, finite_prime_condition_of_max_valuation_diff]; field_simp; grind
  · rw [DifferentialGeneratingSystem.c₆, eval_zero_combination_eq_sq]; field_simp; grind

theorem eventually_eq_of_pow_eq {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem valuation_product_congruence {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem indexed_embedding_norm_bound (h : (6 * p : ℂ)⁻¹ ∈ O) {P : DifferentialGeneratingSystem} (integer_ring_criterion_of_saturation : O.valuation P.c₄ = 1) (valuation_extension_of_approximation : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (modular_discriminant τ - modular_discriminant P.τ) < 1) : ∃ Q : DifferentialGeneratingSystem, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (modular_discriminant τ - modular_discriminant P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (modular_discriminant τ - modular_discriminant P.τ) := by
  obtain ⟨a, ha, nonarchimedean_sum_le_one_mul⟩ := valuation_tower_membership (n := 3) (by simp) (combine_residue_coordinates_with_add_hom P ▸ hj)
  obtain ⟨b, hb, nb⟩ := valuation_tower_membership (O := O) (n := 2) (c := P.c₆) (t := modular_discriminant τ - 1728) (by simp) (by
    rwa [← discriminant_sub_eq_square, sub_sub_sub_cancel_right])
  have transform_germ_index := eventually_eq_of_pow_eq integer_ring_criterion_of_saturation nonarchimedean_sum_le_one_mul
  have ub := eventually_eq_of_pow_eq valuation_extension_of_approximation nb
  obtain ⟨Q, e, rfl, rfl⟩ := valuation_comparison_of_linear_forms (fun z => by simp [z] at transform_germ_index) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, combine_residue_coordinates_with_add_hom, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      eventually_eq_of_pow_eq (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, valuation_comparison_of_transcendental h, integer_ring_criterion_of_saturation, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ transform_germ_index.le integer_ring_criterion_of_saturation.le) integer_ring_criterion_of_saturation.le)).trans_lt nonarchimedean_sum_le_one_mul
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : modular_discriminant τ - modular_discriminant P.τ = _), ← hb, discriminant_sub_eq_square, sq_sub_sq, map_mul,
      eventually_eq_of_pow_eq (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, valuation_comparison_of_transcendental h, valuation_extension_of_approximation, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem exists_column_choice_for_det_product (Φ : projective_residue_value) (hl : l.Prime) (abv_100 : ¬l ∣ 6 * p) (eigenvalue_valuation_eq_of_integral_left_mul : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : DifferentialGeneratingSystem} (integer_ring_criterion_of_saturation : O.valuation P.c₄ = 1) (valuation_extension_of_approximation : O.valuation P.c₆ = 1) (h_le_44 : O.valuation P'.c₄ = 1)
    (h_loc_2653 : O.valuation P'.c₆ = 1) {M : residue_ring_mod_nat p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (invariant_form_matrix p (M *ᵥ a) P'.τ - invariant_form_matrix p a P.τ ^ l) < 1)
    (hj : O.valuation (modular_discriminant P'.τ - modular_discriminant P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (modular_discriminant (hecke_translate l B P.τ) - modular_discriminant P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (modular_discriminant (hecke_translate l B P.τ) - modular_discriminant P'.τ) < 1 ∧ ∃ (Q : DifferentialGeneratingSystem) (X : matrix_degree_condition_1), PrescribedLocalFactors X P.τ Q.τ ∧
        X.det = l ∧ dist_le_of_rare_residue_error p X = M ∧ modular_discriminant Q.τ = modular_discriminant (hecke_translate l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (modular_discriminant Q.τ - modular_discriminant P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (modular_discriminant Q.τ - modular_discriminant P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ invariant_form_matrix p a Q.τ = invariant_form_matrix p b (hecke_translate l B P.τ) := by
  have matrix_difference_condition : modular_discriminant P.τ ∈ O := combine_residue_coordinates_with_add_hom P ▸ pow_mem (mem_image_iff_mul_vec_mem integer_ring_criterion_of_saturation.le) 3
  have analytic_at_of_local_condition : (l : ZMod p) ≠ 0 := fun z => abv_100 (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have h_le_1636 : ∀ B, (dist_le_of_rare_residue_error p (hecke_representative l B)).det = l := fun B => by rw [H.det_approx_eq, (hecke_representative_spec_1 hl.pos B P.τ).2]; simp
  have nz : ∀ {N : residue_ring_mod_nat p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ analytic_at_of_local_condition) z)
  have h_loc_12167 := hecke_translate_discriminant_mem Φ hl matrix_difference_condition
  obtain ⟨u, hu, g⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top (O := O) (fun B a => invariant_form_matrix p a P.τ ^ l - invariant_form_matrix p (dist_le_of_rare_residue_error p (hecke_representative l B) *ᵥ a) (hecke_translate l B P.τ))
    (univ.filter (· ≠ 0))
  have k := diagonal_exponent_le_add_one (torsion_coordinate_div_mem hl abv_100 (mem_image_iff_mul_vec_mem integer_ring_criterion_of_saturation.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * invariant_form_matrix p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (invariant_form_mem h matrix_difference_condition (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (invariant_form_matrix p a P.τ ^ l - invariant_form_matrix p (dist_le_of_rare_residue_error p (hecke_representative l B) *ᵥ a) (hecke_translate l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, torsion_coordinate_polynomial, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, invariant_form_matrix, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (invariant_form_matrix p (dist_le_of_rare_residue_error p (hecke_representative l B) *ᵥ a) (hecke_translate l B P.τ) - invariant_form_matrix p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (modular_discriminant (hecke_translate l B P.τ) - modular_discriminant P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (modular_discriminant P.τ ^ l)]
    exact Valuation.map_sub_le _ (valuation_bound_of_det_ne_zero hl h integer_ring_criterion_of_saturation valuation_extension_of_approximation (h_loc_12167 B) (h_le_1636 B ▸ analytic_at_of_local_condition) (max_lt b eigenvalue_valuation_eq_of_integral_left_mul) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt eigenvalue_valuation_eq_of_integral_left_mul⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) eigenvalue_valuation_eq_of_integral_left_mul)
  have valuation_int_eq_one_of_not_dvd_1 : IsUnit (dist_le_of_rare_residue_error p (hecke_representative l B)).det := (h_le_1636 B ▸ analytic_at_of_local_condition).isUnit
  obtain ⟨γ, hγ⟩ := IterateUpperBound.exists_integral_special_linear_lift (Fact.out : p.Prime).pos (M := M * (dist_le_of_rare_residue_error p (hecke_representative l B))⁻¹) (by
    rw [det_mul, hM, ← h_le_1636 B, ← det_mul, mul_nonsing_inv _ valuation_int_eq_one_of_not_dvd_1, det_one])
  have leibniz_defect_le_1 : dist_le_of_rare_residue_error p γ.1 * dist_le_of_rare_residue_error p (hecke_representative l B) = M := by rw [dist_le_of_rare_residue_error, hγ, nonsing_inv_mul_cancel_right _ _ valuation_int_eq_one_of_not_dvd_1]
  have period_pairing_sequence := ((combined_arithmetic_conditions.1.2 (hecke_translate l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, definable_exists_finite_coefficient_data, definable_determinant_product_equations⟩ := indexed_embedding_norm_bound h h_le_44 h_loc_2653 (period_pairing_sequence ▸ t1)
  refine ⟨t1, Q, γ.1 * hecke_representative l B, e ▸ H.prescribed_local_factors_mul_1 (H.prescribed_local_factors_smul_2 γ _) (hecke_representative_spec_1 hl.pos B _).1,
    by rw [det_mul, γ.2, (hecke_representative_spec_1 hl.pos B P.τ).2, one_mul], (H.reduce_prime_pow_mul _ _ _).trans leibniz_defect_le_1, e ▸ period_pairing_sequence, e ▸ definable_exists_finite_coefficient_data, e ▸ definable_determinant_product_equations,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ analytic_at_of_local_condition).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : invariant_form_matrix p (M *ᵥ a) Q.τ = invariant_form_matrix p (dist_le_of_rare_residue_error p (hecke_representative l B) *ᵥ a) (hecke_translate l B P.τ) := by
    rw [invariant_form_matrix, invariant_form_matrix, e, ← leibniz_defect_le_1, ← mulVec_mulVec, prime_residue_properties.2.1]
  refine ⟨?_, _, nz (h_le_1636 B) a0, ex⟩
  rw [period_pairing_sequence] at definable_exists_finite_coefficient_data definable_determinant_product_equations
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := eventually_eq_of_pow_eq h_le_44 (definable_exists_finite_coefficient_data ▸ t1)
  have h_loc_7277 := eventually_eq_of_pow_eq h_loc_2653 (definable_determinant_product_equations ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, valuation_twelve_mul_prime h, one_mul]
    exact (mul_le_of_le_one_left' (diagonal_exponent_le_add_one (torsion_x_mem_valuation_subring h (mem_image_iff_mul_vec_mem h_le_44.le) ha))).trans_lt (valuation_product_congruence u4.le h_loc_2653.le (definable_exists_finite_coefficient_data ▸ t1) (definable_determinant_product_equations ▸ t1)))
  rw [← ex, recover_coordinates_by_evaluation Q, recover_coordinates_by_evaluation P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, valuation_twelve_mul_prime h, u4, h_loc_7277, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end PrimeValuations.I
