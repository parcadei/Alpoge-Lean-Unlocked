module
public import P.LabelledFamilyValueTriple_M83537

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]
variable {A : Isr_100 k L} {n : ℕ}

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem pow_mem_divisor_space {w : L} (hw : w ∈ galois_double_theta_translate A) (j : ℕ) : w ^ j ∈ galois_double_theta_translate ((j : ℤ) • A) := by
  induction j with
  | zero => simp [mem_divisor_space_iff]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mul_mem_divisor_space_add ih hw

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem monomial_mem_divisor_space {io : Type} {e : io → L} (he : ∀ a, e a ∈ galois_double_theta_translate A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ galois_double_theta_translate ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [mem_divisor_space_iff]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using mul_mem_divisor_space_add (pow_mem_divisor_space (he a) b) ih

omit [IsAlgClosed k] [Mie_100 k L] in
theorem bounded_monomial_span_le_divisor_space {io : Type} {e : io → L} (he : ∀ a, e a ∈ galois_double_theta_translate A) (m : ℕ) :
    bounded_monomial_span k e m ≤ galois_double_theta_translate ((m : ℤ) • A) := by
  rw [bounded_monomial_span, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ galois_double_theta_translate _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact monomial_mem_divisor_space he d

private theorem SmoothPlanePresentation.exists_polynomial_eval_representation_1 {s : Fin 3 → L} {G : k[X][Y]}
    (h : SmoothPlanePresentation A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ galois_double_theta_translate ((m : ℤ) • A)) :
    ∃ q : k[X][Y], bivariate_total_degree_le_1 (m + G.natDegree) q ∧
      w * eval_bivariate_triple s G = polynomial_map_of_coefficients (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.derivative_coefficient_map_eq hw
  have h0 := h.toAnalyticGroupCoordinatesAtOne.local_factor_congruence.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.ternary_derivative_formula, mul_left_comm, he, hq.subset_polynomial_expansion h0, hq'.subset_polynomial_expansion h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem iterated_derivative_bound_or_swap {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : SmoothPlanePresentation A s G) (h' : SmoothPlanePresentation A s' G') (hA : A.degree = n)
    (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (hcov : ∀ P, iterated_derivative_bound (triple_invariant s) (ternary_expression s) G P ∨ iterated_derivative_bound (triple_invariant s') (ternary_expression s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ galois_double_theta_translate ((m : ℤ) • A)) :
    ∃ al ∈ galois_double_theta_translate (((m - j * n : ℕ) : ℤ) • A), ∃ h_loc_18757 ∈ galois_double_theta_translate (((m - j * n : ℕ) : ℤ) • A),
      w = eval_bivariate_triple s G ^ j * al + eval_bivariate_triple s' G' ^ j * h_loc_18757 := by
  have ten_101 {t : Fin 3 → L} {F : k[X][Y]} (ht : SmoothPlanePresentation A t F) :
      F.natDegree = n ∧ eval_bivariate_triple t F ^ j ∈ galois_double_theta_translate (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, iterated_derivative_bound (triple_invariant t) (ternary_expression t) F P →
          derivation_regular_at (((j * n : ℕ) : ℤ) • A) (eval_bivariate_triple t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.nat_degree_eq; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := pow_mem_divisor_space ht.eval_triple_mem_associated_space j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.triple_derivative_iff P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, h_loc_17913⟩ := ten_101 h
  obtain ⟨-, h_le_7456, h_arg_13738⟩ := ten_101 h'
  have hg' : (2 * prime_matrix_condition_of_siegel_geometry k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, dependent_of_height_axioms, rfl⟩, _, ⟨h_loc_18757, h_le_2985, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((divisor_degree_estimate hH h_le_7456 (pow_ne_zero _ h.eval_triple_ne_zero_of_smooth)
      (pow_ne_zero _ h'.eval_triple_ne_zero_of_smooth) (fun P => (hcov P).imp (h_loc_17913 P) (h_arg_13738 P)) exists_weighted_homogeneous_monic_relation).le hw)
  rw [hD] at dependent_of_height_axioms h_le_2985
  exact ⟨al, dependent_of_height_axioms, h_loc_18757, h_le_2985, rfl⟩

theorem derivative_bound_or_of_plane_presentations {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : SmoothPlanePresentation A s G)
    (h' : SmoothPlanePresentation A s' G') (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (hcov : ∀ P, iterated_derivative_bound (triple_invariant s) (ternary_expression s) G P ∨ iterated_derivative_bound (triple_invariant s') (ternary_expression s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ galois_double_theta_translate ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], bivariate_total_degree_le_1 (m - n) q ∧ bivariate_total_degree_le_1 (m - n) q' ∧
      w = polynomial_map_of_coefficients (m - n) q (s 0) (s 1) (s 2) * eval_bivariate_triple s G +
        polynomial_map_of_coefficients (m - n) q' (s' 0) (s' 1) (s' 2) * eval_bivariate_triple s' G' := by
  obtain ⟨al, dependent_of_height_axioms, h_loc_18757, h_le_2985, rfl⟩ := iterated_derivative_bound_or_swap h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.nat_degree_eq; omega
  have hN' : G'.natDegree = n := by have := h'.nat_degree_eq; omega
  obtain ⟨q, hq, he⟩ := h.exists_polynomial_eval_representation_1 (by omega) dependent_of_height_axioms
  obtain ⟨q', hq', lie_bracket_eq_zero_of_ne⟩ := h'.exists_polynomial_eval_representation_1 (by omega) h_le_2985
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' lie_bracket_eq_zero_of_ne
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← lie_bracket_eq_zero_of_ne]
  ring

theorem iterated_derivative_bound_or {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : SmoothPlanePresentation A s G)
    (h' : SmoothPlanePresentation A s' G') (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (hcov : ∀ P, iterated_derivative_bound (triple_invariant s) (ternary_expression s) G P ∨ iterated_derivative_bound (triple_invariant s') (ternary_expression s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ galois_double_theta_translate ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], bivariate_total_degree_le_1 m q ∧ bivariate_total_degree_le_1 m q' ∧
      w = polynomial_map_of_coefficients m q (s 0) (s 1) (s 2) + polynomial_map_of_coefficients m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, dependent_of_height_axioms, h_loc_18757, h_le_2985, rfl⟩ := iterated_derivative_bound_or_swap h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.nat_degree_eq; omega
  have hN' : G'.natDegree = n := by have := h'.nat_degree_eq; omega
  obtain ⟨q, hq, he⟩ := h.exists_polynomial_eval_representation_1 (by omega) dependent_of_height_axioms
  obtain ⟨q', hq', lie_bracket_eq_zero_of_ne⟩ := h'.exists_polynomial_eval_representation_1 (by omega) h_le_2985
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' lie_bracket_eq_zero_of_ne
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← lie_bracket_eq_zero_of_ne]
  ring

theorem bounded_monomial_span_eq {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n) (hc : polynomial_ring_condition k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    bounded_monomial_span k e m = galois_double_theta_translate ((m : ℤ) • A) := by
  have lie_bracket_eq_zero_of_ne : ∀ a, e a ∈ galois_double_theta_translate A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (bounded_monomial_span_le_divisor_space lie_bracket_eq_zero_of_ne m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := exists_smooth_plane_presentations (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := iterated_derivative_bound_or h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      monomial_triple e la i ∈ bounded_monomial_span k e 1 := by
    rw [bounded_monomial_span_one]
    exact labelled_value_mem_span e (la i)
  exact add_mem (polynomial_map_mem_bounded_monomial_span (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (polynomial_map_mem_bounded_monomial_span (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem theta_translate_product_1 {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n) (hc : polynomial_ring_condition k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) {u v N : ℕ} {U V : L}
    (hU : U ∈ galois_double_theta_translate ((u : ℤ) • A)) (hV : V ∈ galois_double_theta_translate ((v : ℤ) • A)) (h_loc_10578 : U ≠ 0) (hV0 : V ≠ 0)
    (hme_109 : ∀ P, derivation_regular_at ((u : ℤ) • A) U P ∨ derivation_regular_at ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ galois_double_theta_translate ((N : ℤ) • A)) :
    ∃ b ∈ bounded_monomial_span k e (N - u), ∃ b' ∈ bounded_monomial_span k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * prime_matrix_condition_of_siegel_geometry k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((divisor_degree_estimate hU hV h_loc_10578 hV0 hme_109 exists_weighted_homogeneous_monic_relation).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [bounded_monomial_span_eq hA hg hc he (by omega)]
  · rwa [bounded_monomial_span_eq hA hg hc he (by omega)]

end w_arith.scalar_extension_condition_1
