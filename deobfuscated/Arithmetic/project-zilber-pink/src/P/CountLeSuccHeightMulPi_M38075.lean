import P.AlgebraicIndependentOfAdjoinEqTop_M79938
import P.AffineHeightLeOfPullbackVanishes_M96787
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.HypersurfaceAnalyticMatrixCondition_M88707

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
variable {D : IsHypersurfacePresentation}

theorem count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy := lie_trace_nondegeneracy_of_extension lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2
theorem order_ideal_card_bound {V : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} {t t' : complex_coordinate_condition D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -killing_pairing_ne_zero D (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t')) x) (h : D.lie_subspace_compatible V y)
    (m : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ V) (o : ∀ x ∈ V, (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t' - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, ComplexVectorPairData D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := count_le_succ_height_mul_pi D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := MatrixNorm_1.affine_height_le_of_pullback_vanishes D t' V y N v pr h pj
  have k : (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t') := sub_eq_zero.1 (local_approximation_bound.eq_zero_of_residue_pairings h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem proj_comp_smul_add (t₀ : complex_coordinate_condition D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.lie_subspace_compatible V y → finite_index_span_condition V B → ∃ (l : ℤ) (w : complex_coordinate_condition D.n ℤ), 0 < l ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀ - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := local_bound_matrix_image (D.n + 1)
  obtain ⟨b, hb⟩ := mat_100 D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (scaled_mul_mem_filtration D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |scaled_mul_mem_filtration D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := exists_simple_lie_algebra_realization (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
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
    have exists_unimodular_congr_lower_bound_of_diag : scaled_mul_mem_filtration D.L ℚ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (scaled_mul_mem_filtration D.L ℤ *ᵥ s) := (int_mul_vec_cast_rat _ _).symm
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
