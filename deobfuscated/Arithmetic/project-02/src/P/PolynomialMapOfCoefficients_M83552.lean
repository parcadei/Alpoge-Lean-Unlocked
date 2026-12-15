module
public import P.Closed_M60519
public import P.FgAdjoinAndIsTranscendenceBasis_M25435

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d e n : ℕ} {u v G : R[X][Y]}

theorem reindex_preserves_degree_bound (A : degree_polynomial_data d → R) : bivariate_total_degree_le_1 d (coordinate_reindex_condition A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeff_eq_zero_of_total_degree_lt A (by omega))

theorem bivariate_degree_bound (A : degree_polynomial_data n → R) : bivariate_total_degree_le_1 n (polynomial_bound_reindex A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeff_coeff_eq_zero_of_lt_add A (by omega))

theorem indexed_polynomial_bidegree_bound (a : Fin (n + 1) × Fin (n - 1)) : bivariate_total_degree_le_1 (2 * n) (indexed_bivariate_polynomial R n a) := by
  intro i j hij
  rw [indexed_bivariate_polynomial, coeff_monomial] at hij
  split_ifs at hij with hj
  · rw [coeff_monomial] at hij
    split_ifs at hij with hi
    · have := a.1.isLt
      have := a.2.isLt
      omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem bivariate_total_degree_le_1.smul (h : bivariate_total_degree_le_1 d u) (c : R) : bivariate_total_degree_le_1 d (c • u) := by
  intro i j hij
  simp only [coeff_smul, smul_eq_mul] at hij
  exact h i j (right_ne_zero_of_mul hij)

theorem bivariate_total_degree_le_1.polynomial_family_transform (h : bivariate_total_degree_le_1 d u) : bivariate_total_degree_le_1 (d - 1) (polynomial_family_transform u) := by
  intro i j hij
  rw [polynomial_family_transform_coeff, coeff_derivative] at hij
  have := h (i + 1) j (left_ne_zero_of_mul hij)
  omega

theorem bivariate_total_degree_le_1.scalar_extension_combine (hG : bivariate_total_degree_le_1 n G) (h : bivariate_total_degree_le_1 d u) : bivariate_total_degree_le_1 (n + d - 1) (scalar_extension_combine G u) := by
  exact ((hG.derivative_coeff_bound.mul h.polynomial_family_transform).fg_adjoin_and_is_transcendence_basis (hG.polynomial_family_transform.mul h.derivative_coeff_bound)).mono (by omega)

theorem bivariate_total_degree_le_1.scalar_extension_ternary (hG : bivariate_total_degree_le_1 n G) (h : bivariate_total_degree_le_1 d u) (h' : bivariate_total_degree_le_1 e v) :
    bivariate_total_degree_le_1 (n + d + e) (scalar_extension_ternary G u v) := by
  exact ((h.mul (hG.scalar_extension_combine h')).mono (by omega)).fg_adjoin_and_is_transcendence_basis ((h'.mul (hG.scalar_extension_combine h)).mono (by omega))

private theorem degree_condition_mod_monic (hm : G.Monic) (hG : bivariate_total_degree_le_1 G.natDegree G) :
    ∀ (k : ℕ) (u : R[X][Y]), u.natDegree < k → bivariate_total_degree_le_1 d u → bivariate_total_degree_le_1 d (u %ₘ G) := by
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact fun i j hij => absurd (Subsingleton.elim _ _) hij
    | inr hR =>
    rcases eq_or_ne u 0 with rfl | hu0
    · rwa [zero_modByMonic]
    by_cases hlt : u.degree < G.degree
    · rwa [(modByMonic_eq_self_iff hm).2 hlt]
    have hle : G.degree ≤ u.degree := not_lt.1 hlt
    have hN : G.natDegree ≤ u.natDegree := natDegree_le_natDegree hle
    have hud := h.minpoly_nat_degree_le_of_size
    set t : R[X][Y] := C u.leadingCoeff * Y ^ (u.natDegree - G.natDegree) with ht
    have exists_weighted_homogeneous_monic_relation := div_wf_lemma ⟨hle, hu0⟩ hm
    have key : u %ₘ G = (u - G * t) %ₘ G := by
      rw [sub_modByMonic, self_mul_modByMonic hm, sub_zero]
    have h_le_3987 : bivariate_total_degree_le_1 d (u - G * t) := by
      refine h.fg_adjoin_and_is_transcendence_basis ((hG.mul ((bivariate_degree_constant (h.coeff_degree_le_of_order u.natDegree)).mul
        (bivariate_degree_y.pow (u.natDegree - G.natDegree)))).mono ?_)
      omega
    rw [key]
    rcases eq_or_ne (u - G * t) 0 with h0 | h0
    · rw [h0, zero_modByMonic]
      exact fun i j hij => by simp at hij
    exact ih _ ((natDegree_lt_natDegree h0 exists_weighted_homogeneous_monic_relation).trans_le (Nat.lt_succ_iff.1 hk)) h_le_3987

theorem bivariate_total_degree_le_1.submodule_limit_model_mod_by_monic (hm : G.Monic) (hG : bivariate_total_degree_le_1 G.natDegree G) (h : bivariate_total_degree_le_1 d u) :
    bivariate_total_degree_le_1 d (u %ₘ G) := by
  exact degree_condition_mod_monic hm hG (u.natDegree + 1) u (Nat.lt_succ_self _) h

theorem bivariate_total_degree_le_1.polynomial_map_of_coefficients {a b c : R[X][Y]} (ha : bivariate_total_degree_le_1 e a) (hb : bivariate_total_degree_le_1 e b) (hc : bivariate_total_degree_le_1 e c) (d : ℕ)
    (q : R[X][Y]) : bivariate_total_degree_le_1 (d * e) (polynomial_map_of_coefficients d q a b c) := by
  refine bivariate_total_degree_le_1.pol_100 _ fun j hj => bivariate_total_degree_le_1.pol_100 _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  have h0 : bivariate_total_degree_le_1 0 (algebraMap R R[X][Y] ((q.coeff j).coeff i)) := by
    rw [Polynomial.algebraMap_apply]
    exact bivariate_degree_constant (by simp)
  refine (((h0.mul (hb.pow i)).mul (hc.pow j)).mul (ha.pow (d - i - j))).mono (le_of_eq ?_)
  have hd : i + j + (d - i - j) = d := by omega
  calc 0 + i * e + j * e + (d - i - j) * e = (i + j + (d - i - j)) * e := by ring
    _ = d * e := by rw [hd]

theorem map_polynomial_of_coefficients_1 [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (d : ℕ) (q : R[X][Y]) (a b c : S) :
    f (polynomial_map_of_coefficients d q a b c) = polynomial_map_of_coefficients d q (f a) (f b) (f c) := by
  simp only [polynomial_map_of_coefficients, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem map_coefficient_polynomial_1 (f : R →+* S) (d : ℕ) (q a b c : R[X][Y]) :
    polynomial_map_of_coefficients d (q.map (mapRingHom f)) (a.map (mapRingHom f)) (b.map (mapRingHom f)) (c.map (mapRingHom f)) =
      (polynomial_map_of_coefficients d q a b c).map (mapRingHom f) := by
  simp [polynomial_map_of_coefficients, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

theorem polynomial_map_sum_smul [Algebra R S] {α : Type} (s : Finset α) (d : ℕ) (t : α → R) (q : α → R[X][Y])
    (a b c : S) : polynomial_map_of_coefficients d (∑ l ∈ s, t l • q l) a b c = ∑ l ∈ s, t l • polynomial_map_of_coefficients d (q l) a b c := by
  simp only [polynomial_map_of_coefficients, finsetSum_coeff, coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]
  ring

theorem bivariate_total_degree_le_1.eval_homogenization_mul [Algebra R S] (h : bivariate_total_degree_le_1 d u) (w a b : S) :
    w_arith.scalar_extension_condition_1.polynomial_map_of_coefficients d u w (a * w) (b * w) = w ^ d * aevalAeval a b u := by
  rw [h.binary_eval_eq_map_eval, ← polynomial_map_smul, mul_one, mul_comm a, mul_comm b]

theorem ring_relation_condition.polynomial_map_of_coefficients {ι : Type} {E A B C : polynomial_family_type_1 ι} (hE : ring_relation_condition E) (hA : ring_relation_condition A) (hB : ring_relation_condition B)
    (hC : ring_relation_condition C) (d : ℕ) : ring_relation_condition fun R _ x => w_arith.scalar_extension_condition_1.polynomial_map_of_coefficients d (E R x) (A R x) (B R x) (C R x) := by
  intro R S _ _ f x
  simp only [hE R S f x, hA R S f x, hB R S f x, hC R S f x]
  exact map_coefficient_polynomial_1 f d _ _ _ _

end w_arith.scalar_extension_condition_1
