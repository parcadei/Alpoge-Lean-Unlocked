import P.DistLeOfRareResidueError_M13224
import P.IsTranscendenceBasisSumElim_M75183

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.fib_100.bounded_integral_flat_relation
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
open MatrixSubmoduleGeometry (pairing_condition_of_abs_det_le)
theorem cut_out_in_polynomial_weight {n c : ℕ} (H : ∀ (W : RootCorootAxioms n) X, CutOutInWeight_1 W X → finite_index_span_condition W ((X + 2) ^ c)) : ∀ (V : RootCorootAxioms n) X, finite_index_span_condition V X → CutOutInWeight_1 V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot_singleton_coordinate x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (algebraic_independent_of_adjoin_eq_top (W := dot_singleton_coordinate w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ ⨅ x ∈ V, dot_singleton_coordinate x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (algebraic_independent_of_adjoin_eq_top (W := dot_singleton_coordinate x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end finite_scale_index.fib_100.bounded_integral_flat_relation
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
attribute [local irreducible] PolynomialMethods.A
set_option maxSynthPendingDepth 3
variable {D : IsHypersurfacePresentation}
theorem exists_quadratic_form_comparison {n s : ℕ} {M : transform_compatible n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : complex_coordinate_condition n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem exists_scaled_projection (ke : PolynomialMethods.number_field_polynomial_bound.field_integral_degree_bound_condition) {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (sz : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) (t₀ : complex_coordinate_condition D.n ℤ) (ht : ∀ i, |t₀ i| ≤ valuation_filtration_piece) :
    ∃ c ≤ PolynomialMethods.A 35 valuation_filtration_piece, ∀ V y (B : ℕ), D.lie_subspace_compatible V y → finite_index_span_condition V B → ∃ (l : ℤ) (w : complex_coordinate_condition D.n ℤ), 0 < l ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (ke (D.n + 1) (PolynomialMethods.A 1 valuation_filtration_piece) (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n valuation_filtration_piece definable_vector_combination hn
  replace hb := cut_out_in_polynomial_weight hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ PolynomialMethods.A 3 valuation_filtration_piece, ∀ p : Fin D.n × Fin D.n, max (scaled_mul_mem_filtration D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (PolynomialMethods.number_field_polynomial_bound.B.exists_uniform_structure_bound definable_vector_combination sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |scaled_mul_mem_filtration D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : RootCorootAxioms (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ - p ∘ Fin.succ) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (dot_singleton_coordinate (scaled_mul_mem_filtration D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (scaled_mul_mem_filtration D.L ℚ *ᵥ x) (p 0 • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : complex_coordinate_condition (D.n + 1) ℚ) (r : ℤ) (s : complex_coordinate_condition D.n ℤ), p ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s :=
    fun p r s => Fin.sum_univ_succ _
  have polynomial_family_relation_of_det_bound : ∀ {n} (u : complex_coordinate_condition n ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (-u) = -prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : complex_coordinate_condition (D.n + 1) ℚ) (s : complex_coordinate_condition D.n ℤ), p ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Fin.cons (t₀ ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ s) (-(scaled_mul_mem_filtration D.L ℤ *ᵥ s))) =
      (p 0 • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ - p ∘ Fin.succ) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s := fun p s => by
    have exists_unimodular_congr_lower_bound_of_diag : scaled_mul_mem_filtration D.L ℚ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (scaled_mul_mem_filtration D.L ℤ *ᵥ s) := (local_approximation_bound.int_mul_vec_cast_rat _ _).symm
    have mul_ad_eq_zero_of_weights : ∀ u : complex_coordinate_condition D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u := fun u => by simp [dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    rw [e0, exists_unimodular_congr_lower_bound_of_diag, mul_ad_eq_zero_of_weights, polynomial_family_relation_of_det_bound, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have ope_100 := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ s) (-(scaled_mul_mem_filtration D.L ℤ *ᵥ s))) '' {a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(scaled_mul_mem_filtration D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => norm_sq_mul_pow_le_sum_of_squares (K1 i) q.2
      exact Fin.cases ((norm_sq_mul_pow_le_sum_of_squares K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      algebraic_independent_of_adjoin_eq_top (W := (dot_singleton_coordinate (p 0 • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ - p ∘ Fin.succ)).comap (scaled_mul_mem_filtration D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, is_compatible_lie_extension, d⟩, -⟩ := count_le_succ_height_mul_pi D V y h
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := d t₀
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ : ∃ p : complex_coordinate_condition (D.n + 1) ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne' : (N : ℚ) ≠ 0) (algebraic_independent_of_adjoin_eq_top (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) ope_100
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u))).2 ⟨u1, mem_subfield_of_algebraic_sequence⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [polynomial_family_relation_of_det_bound]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 projection_eq_of_bracket_eq_zero)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) projection_eq_of_bracket_eq_zero))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation
attribute [local irreducible] PolynomialMethods.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem finite_matrix_polynomial_bound_2 : PolynomialMethods.number_field_polynomial_bound.finite_matrix_compatibility := fun ke D valuation_filtration_piece definable_vector_combination sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -killing_pairing_ne_zero D (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := exists_scaled_projection ke definable_vector_combination sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := PolynomialMethods.number_field_polynomial_bound.B.exists_uniform_structure_bound definable_vector_combination sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ PolynomialMethods.A 5 valuation_filtration_piece, ∀ u x, ‖toBilin' (scaled_mul_mem_filtration D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    exists_quadratic_form_comparison fun i j => by
      rw [show scaled_mul_mem_filtration D.L ℝ i j = (scaled_mul_mem_filtration D.L ℤ i j : ℤ) by simp [scaled_mul_mem_filtration], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun V y B κ P h sp bounded_bilinear_relation_complexity ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace bounded_bilinear_relation_complexity := bounded_bilinear_relation_complexity.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp bounded_bilinear_relation_complexity ⊢
  obtain ⟨l, w, analytic_at_of_local_condition, tez_100, twm_100, analytic_tensor_entry⟩ := pj V y Y h sp
  obtain ⟨m, g, exi_136, g1, -, g2⟩ := is_transcendence_basis_sum_elim (fun a => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V ∧ ∀ i, |a i| ≤ Y) (algebraic_independent_of_adjoin_eq_top sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← int_109] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) tez_100)))
  obtain ⟨ν, n1, power_growth_estimate_of_le_pow⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w + ∑ l, (ν l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l)) P ≠ 0 := by
    by_contra! z
    have := exists_finite_analytic_test _ _ bounded_bilinear_relation_complexity z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : complex_coordinate_condition D.n ℤ, ∑ l, (ν l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.sum_apply], fun i =>
      (norm_sq_mul_pow_le_sum_of_squares (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (int_109 ▸ Nat.mul_le_mul_right _ exi_136))⟩
  have mul_vec_eq_zero_of_det_ne_zero : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at power_growth_estimate_of_le_pow
  have e : ∀ (k : ℤ) (u : complex_coordinate_condition D.n ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k • u + s) = (k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s := fun k u => funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -killing_pairing_ne_zero D (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀) + cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s) :=
      funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    have evr_100 := hA (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)) x
    have blm_100 : ‖cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]; exact_mod_cast s2 i
    have def_100 := mul_le_mul_of_nonneg_right (mul_le_mul hK blm_100 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have par_102 := h0 x hx
    have auxiliary_height_bound := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast analytic_at_of_local_condition : (1 : ℝ) ≤ l) par_102 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at evr_100
    rw [killing_pairing_ne_zero] at auxiliary_height_bound
    rw [e', killing_pairing_ne_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, deformed_anticommutator⟩ := order_ideal_card_bound (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ tez_100) mul_vec_eq_zero_of_det_ne_zero) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, twm_100 x hx, smul_zero]
  · refine ⟨_, x, x1, deformed_anticommutator, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (analytic_tensor_entry i) (Int.natCast_nonneg _)
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
