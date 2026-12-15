import P.PolynomialExpressionBoundMapOfMonomial_M36237

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial

theorem norm_root_le_of_coeff_bound_1 {x : ℂ} {c : ℕ → ℂ} {n : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) (hc : ∀ k < n, ‖c k‖ ≤ B * R ^ (n - k)) : ‖x‖ ≤ n * B * R := by
  by_contra hn
  rw [not_le] at hn
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, n = m + 1)
  · simp at h
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hB
  have h2 : R ≤ ‖x‖ := (le_mul_of_one_le_left (by linarith) h1).trans hn.le
  have h3 : ‖x‖ ^ (m + 1) ≤ (m + 1 : ℕ) * (B * R * ‖x‖ ^ m) := by
    rw [← norm_pow, ← neg_eq_of_add_eq_zero_right h, norm_neg, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range]))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have := hc k (by omega)
    rw [show k + j + 1 - k = j + 1 by omega] at this
    rw [norm_mul, norm_pow]
    calc _ ≤ B * R ^ (j + 1) * ‖x‖ ^ k := by gcongr
      _ = B * R * (R ^ j * ‖x‖ ^ k) := by ring
      _ ≤ B * R * (‖x‖ ^ j * ‖x‖ ^ k) := by gcongr
      _ = _ := by ring
  have h4 : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at h3
  nlinarith

variable {σ L : Type} [Field L] {T : σ → L}

theorem finite_place_sum.exists_bounded_local_ideal_expansion {D : ℕ} {B : ℝ} (h : 0 ≤ B) : finite_place_sum T 0 D B :=
  ⟨zero_mem _, fun φ ρ h1 _ => by rw [place_val_zero, norm_zero]; positivity⟩

theorem root_product_coeff_bound (t : L) {D : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (h : ∀ r ∈ s, finite_place_sum T (t * r) D B) (k : ℕ) :
    finite_place_sum T (t ^ (s.card - k) * (s.map fun r => X - C r).prod.coeff k) ((s.card - k) * D) ((2 * B) ^ s.card) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simpa using finite_place_sum.tendsto_of_flat_valuation_transfer
    | succ k => simpa [coeff_one] using finite_place_sum.exists_bounded_local_ideal_expansion (T := T) (D := 0) zero_le_one
  | cons r s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hr := h r (Multiset.mem_cons_self _ _)
    have p0 : 0 < (2 * B) ^ s.card := by positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C r), pow_succ (2 * B)]
    cases k with
    | zero =>
      have := ((ih 0).mul hr).exi_106.mono (D' := (s.card + 1 - 0) * D) (B' := (2 * B) ^ s.card * (2 * B))
        (le_of_eq (by simp [Nat.succ_mul])) (by nlinarith)
      convert this using 1
      simp; ring
    | succ k =>
      rw [coeff_mul_X_sub_C, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ s.card
      · have e : s.card - k = s.card - (k + 1) + 1 := by omega
        have := ((ih k).fg_adjoin_and_is_transcendence_basis (((ih (k + 1)).mul hr).mono (le_of_eq (by rw [e, Nat.succ_mul])) le_rfl)).mono le_rfl
          (B' := (2 * B) ^ s.card * (2 * B)) (by nlinarith)
        convert this using 1
        rw [e]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (n := k + 1) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
          zero_mul, sub_zero]
        exact (ih k).mono le_rfl (by nlinarith)

theorem finite_place_sum_of_root {a : L} {D : ℕ} {B : ℝ} (hB : 1 ≤ B) {p : L[X]} (hp : p.Monic) (h0 : p.eval a = 0)
    (h : ∀ k < p.natDegree, finite_place_sum T (p.coeff k) ((p.natDegree - k) * D) B) : finite_place_sum T a D (p.natDegree * B) := by
  have ha : a ∈ mem_valuation_subring_of_over T := mem_integral_closure_of_monic_root hp (fun k => by
    rcases lt_trichotomy k p.natDegree with l | rfl | l
    · exact (h k l).1
    · rw [hp.coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt l]; exact zero_mem _) h0
  refine ⟨ha, fun φ ρ h1 h2 => norm_root_le_of_coeff_bound_1 (c := fun k => val φ (p.coeff k)) hB (one_le_pow₀ h1) ?_ fun k hk => ?_⟩
  · have m : ∀ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k ∈ divisor_section_space_1 T := fun k hk =>
      mul_mem (h k (Finset.mem_range.1 hk)).matrix_relation_of_mem (pow_mem (mem_field_of_mem_valuation_set ha) k)
    have := congrArg (val φ) h0
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, place_val_zero,
      has_value_at_add φ (sum_mem m) (pow_mem (mem_field_of_mem_valuation_set ha) _), place_val_linear_combination φ _ m, valuation_bound_of_curve_expansion φ (mem_field_of_mem_valuation_set ha)] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [residue_congr_mul φ (h k (Finset.mem_range.1 hk)).matrix_relation_of_mem (pow_mem (mem_field_of_mem_valuation_set ha) k), valuation_bound_of_curve_expansion φ (mem_field_of_mem_valuation_set ha)]
  · rw [← pow_mul, mul_comm D]; exact (h k hk).2 φ ρ h1 h2

variable [Fintype σ] [CharZero L] [IsAlgClosed L]

theorem closed_embedding_of_finite_place_sum (h0 : integral_differential_tensor_lattice) (hT : IsTranscendenceBasis ℚ T) {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ}
    (h : finite_place_sum T (eval_int_mv_polynomial T f) D B) : ClosedProjectiveEmbedding f D B := fun t ρ h1 h2 => by
  obtain ⟨φ, hφ⟩ := (h0 σ L T hT ℂ).1 t
  have := h.2 φ ρ h1 fun i => hφ i ▸ h2 i
  rw [eval_int_eq_aeval, place_aeval φ (coordinate_mem_generated T)] at this
  simpa only [hφ] using this

theorem exists_minpoly_factorization_by_conjugates {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (a : L) : ∃ s : Multiset L,
    s.card = (minpoly K a).natDegree ∧ (minpoly K a).map (algebraMap K L) = (s.map fun r => X - C r).prod ∧
      ∀ r ∈ s, ∃ g : L ≃ₐ[K] L, g a = r := by
  have := normal_extension (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  refine ⟨_, by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map],
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, fun r hr => minpoly.exists_algEquiv_of_root' hi.isAlgebraic ?_⟩
  rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hr

theorem submodule_polynomial_base_change (h0 : integral_differential_tensor_lattice) (hT : IsTranscendenceBasis ℚ T) {a : L} (ha : a ∈ mem_valuation_subring_of_over T) :
    ∃ p : (MvPolynomial σ ℤ)[X], p.Monic ∧ p.natDegree = finrank_adjoin_le_card_of_galois_labels T a ∧
    p.map (eval_int_mv_polynomial T) = (minpoly (matrix_submodule T) a).map (algebraMap (matrix_submodule T) L) ∧ ∀ (t : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), 1 ≤ B →
      finite_place_sum T (eval_int_mv_polynomial T t * a) D B → ∀ k, ClosedProjectiveEmbedding (t ^ (finrank_adjoin_le_card_of_galois_labels T a - k) * p.coeff k) ((finrank_adjoin_le_card_of_galois_labels T a - k) * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T a) := by
  have := hT.isAlgebraic_field
  have hF := fraction_field_image_of_independent hT.1
  obtain ⟨p, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := eval_int_mv_polynomial T) ((lifts_iff_coeff_lifts _).2 fun k => by
    rw [coeff_map]
    exact hF.mem_of_integral_over_adjoin (mem_iff_is_integral.1 (etale_eval_mem_minimal_prime (mem_valuation_subring_of_over T) (fun g => map_mem_valuation_subring_of_fixing_family (g : L →+* L) (alg_equiv_fix_generator g) ha) k)))
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := matrix_submodule T) a)).map (algebraMap (matrix_submodule T) L))
  refine ⟨p, hm, by rw [hd, natDegree_map]; rfl, e, fun t D B hB h k => closed_embedding_of_finite_place_sum h0 hT ?_⟩
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_minpoly_factorization_by_conjugates (K := matrix_submodule T) a
  rw [map_mul, map_pow, ← coeff_map, e, s2, finrank_adjoin_le_card_of_galois_labels, ← s1]
  refine root_product_coeff_bound _ hB s (fun r hr => ?_) k
  obtain ⟨g, rfl⟩ := mul_vec_eq_zero_of_det_ne_zero r hr
  have := h.algebraic_adjoin_of_dimension_gap g
  rwa [map_mul, hF.algebraic_adjoin_of_dimension_gap] at this

theorem binary_cubic_of_integral_lattice (h0 : integral_differential_tensor_lattice) : binary_cubic_covariant := by
  intro σ L _ _ _ _ T hT a ha
  obtain ⟨p, h1, h2, h3, h4⟩ := submodule_polynomial_base_change h0 hT ha
  exact ⟨p, h1, h2, h3, fun D B hB h k => by simpa using h4 1 D B hB (by simpa using h) k⟩

theorem valuation_bound_of_chordal_distance (h0 : integral_differential_tensor_lattice) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) : valuation_absolute_value_bound_2 := by
  intro σ L _ _ _ _ T hT a D B hB
  refine ⟨fun hK h => ?_, fun p hp e h => finite_place_sum_of_root hB hp e h, fun i m ha h => ?_⟩
  · obtain ⟨f, hf⟩ := (fraction_field_image_of_independent hT.1).mem_of_integral_over_adjoin (b := ⟨a, hK⟩) (mem_iff_is_integral.1 h.1)
    exact ⟨f, hf, closed_embedding_of_finite_place_sum h0 hT (hf ▸ h)⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := submodule_polynomial_base_change h0 hT ha
    have hd : (p.map (eval_int_mv_polynomial T)).natDegree = finrank_adjoin_le_card_of_galois_labels T a := (h1.natDegree_map _).trans h2
    have := finite_place_sum_of_root (T := T) (a := a) (D := D) (B := (2 * B) ^ finrank_adjoin_le_card_of_galois_labels T a) (one_le_pow₀ (by linarith)) (h1.map (eval_int_mv_polynomial T))
      (by rw [h3, eval_map_algebraMap, minpoly.aeval]) fun k _ => by
        have := h4 (MvPolynomial.X i ^ m) D B hB (by simpa using h) k
        rw [← pow_mul] at this
        rw [hd, coeff_map]
        exact finite_place_sum.map_pow_and_aeval_of_map_mul_right ((projection_eq_of_bracket_eq_zero σ _ _ _ i).2.1 _ this)
    rwa [hd] at this

end SiegelGeometry.scalar_extension_condition_1
