module
public import P.LocalFactorCongruence_M51870
public import P.ExistsLtwoCoordinate_M80431
public import P.IndicatorOfGenerateFrom_M34917

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

section DifferentialExactness

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev PairedCoordinateIndices (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def label_polynomial (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def paired_coordinate_polynomial (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : PairedCoordinateIndices n) : MvPolynomial α R :=
  label_polynomial (la 1) ^ (p.1.1 : ℕ) * label_polynomial (la 2) ^ (p.1.2 : ℕ) * label_polynomial (la 0) ^ (n - p.1.1 - p.1.2)

private def lift_bivariate_polynomial_2 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * label_polynomial (la 1) ^ i * label_polynomial (la 2) ^ j * label_polynomial (la 0) ^ (d - i - j)

private def paired_bivariate_polynomial {n : ℕ} (f : PairedCoordinateIndices n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem label_polynomial_is_homogeneous_one (l : α → Fin (c + 1)) :
    (label_polynomial l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem homogeneous_index_polynomial (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : PairedCoordinateIndices n) :
    (paired_coordinate_polynomial la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((label_polynomial_is_homogeneous_one (R := R) (la 1)).pow p.1.1).mul
    ((label_polynomial_is_homogeneous_one (la 2)).pow p.1.2)).mul ((label_polynomial_is_homogeneous_one (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem homogeneous_bivariate_transform (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (lift_bivariate_polynomial_2 la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((label_polynomial_is_homogeneous_one (R := R) (la 1)).pow i)).mul ((label_polynomial_is_homogeneous_one (la 2)).pow j)).mul
        ((label_polynomial_is_homogeneous_one (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem paired_polynomial_degree_lt {n : ℕ} (f : PairedCoordinateIndices n → R) : (paired_bivariate_polynomial f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem paired_polynomial_degree_bound {n : ℕ} (f : PairedCoordinateIndices n → R) : bivariate_total_degree_le_1 n (paired_bivariate_polynomial f) :=
  bivariate_total_degree_le_1.pol_100 _ fun p _ => ((bivariate_degree_constant (natDegree_C_mul_X_pow_le _ _)).mul (bivariate_degree_y.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem bivariate_degree_y_pow (n : ℕ) : bivariate_total_degree_le_1 n (Y ^ n : R[X][Y]) :=
  ((bivariate_degree_y (R := R)).pow n).mono (by simp)

private theorem map_coordinate_polynomial_1 {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : PairedCoordinateIndices n → R) :
    (paired_bivariate_polynomial f).map (mapRingHom φ) = paired_bivariate_polynomial (φ ∘ f) := by
  simp [paired_bivariate_polynomial, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem aeval_map_labelled_polynomial (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((label_polynomial l : MvPolynomial α R).map φ) = labelled_family_value e l := by
  simp [label_polynomial, labelled_family_value]

private theorem aeval_map_monomial_triple (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : PairedCoordinateIndices n) :
    MvPolynomial.aeval e ((paired_coordinate_polynomial la n p : MvPolynomial α R).map φ) =
      monomial_triple e la 1 ^ (p.1.1 : ℕ) * monomial_triple e la 2 ^ (p.1.2 : ℕ) * monomial_triple e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [paired_coordinate_polynomial, aeval_map_labelled_polynomial, monomial_triple]

private theorem eval_transform_eq_monomial_substitution (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((lift_bivariate_polynomial_2 la d q).map φ) =
      polynomial_map_of_coefficients d (q.map (mapRingHom φ)) (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2) := by
  simp [lift_bivariate_polynomial_2, polynomial_map_of_coefficients, aeval_map_labelled_polynomial, monomial_triple, Polynomial.coeff_map]

private theorem homogeneous_monomial_family {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    polynomial_map_of_coefficients n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : PairedCoordinateIndices n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem eval_paired_polynomial_1 {n : ℕ} (f : PairedCoordinateIndices n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (triple_invariant s) (ternary_expression s) (paired_bivariate_polynomial f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [paired_bivariate_polynomial, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, triple_invariant,
    ternary_expression, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem mul_pow_mul_eq_pow_mul_div {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end DifferentialExactness

variable {g d : ℕ} {Ω : Type} {X : Ω → ApproximateRootTranslations g d} {J : Ω → ℝ} {e : ∀ o, Fin (dimension_degree_bound g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)}

theorem exists_labelled_polynomial_1 (hg : 2 ≤ g) (he : ∀ o, (X o).BoundedSectionGenerators (J o) (e o))
    (h : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G) :
    ∃ G : (compatible_sections_subring (fun o => (X o).F) J)[X][Y], G.Monic ∧ bivariate_total_degree_le_1 (8 * g - 8) G ∧
      ∀ o, (X o).labelled_polynomial_condition (e o) la (G.map (mapRingHom (compatible_sections_subring.value_1 o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, monomial_triple (e o) la 0 ≠ 0 := fun o => (hG₀ o).local_factor_congruence.1
  have log_height_nat_cast_le_finrank_mul : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).nat_degree_eq hg
  have h_le_3987 : ∀ o, bivariate_total_degree_le_1 n (G₀ o) := fun o => hn ▸ (hG₀ o).of_forall_coeff_eval hg
  have hΨ : (-(label_polynomial (R := compatible_sections_subring (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((label_polynomial_is_homogeneous_one (R := compatible_sections_subring (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := compatible_sections_subring.homogeneous_substitution_degree_2 e (fun o => hn ▸ (he o).matrix_condition_4)
    (fun p : PairedCoordinateIndices n => paired_coordinate_polynomial la n p) _ (fun p => homogeneous_index_polynomial la p) hΨ (fun o => by
      have hP := (hG₀ o).coordinate_data_of_field_condition
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← log_height_nat_cast_le_finrank_mul o, hP.monic.coeff_natDegree, sub_self]
      have heq : polynomial_map_of_coefficients n (G₀ o - Y ^ n) (monomial_triple (e o) la 0) (monomial_triple (e o) la 1) (monomial_triple (e o) la 2) =
          -(monomial_triple (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [triple_invariant, ternary_expression] at h0
        rw [((h_le_3987 o).fg_adjoin_and_is_transcendence_basis (bivariate_degree_y_pow n)).subset_polynomial_expansion (hs0 o), map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have wed_100 : MvPolynomial.aeval (e o) ((-(label_polynomial (R := compatible_sections_subring (fun o => (X o).F) J) (la 2) ^ n)).map (compatible_sections_subring.value_1 o)) =
          -(monomial_triple (e o) la 2 ^ n) := by
        simp [aeval_map_labelled_polynomial, monomial_triple]
      simp only [aeval_map_monomial_triple]
      rw [wed_100, ← heq]
      exact homogeneous_monomial_family _ hq _)
  refine ⟨Y ^ n + paired_bivariate_polynomial c, monic_X_pow_add (paired_polynomial_degree_lt c), (bivariate_degree_y_pow n).add (paired_polynomial_degree_bound c), fun o => ?_⟩
  have hP := (hG₀ o).coordinate_data_of_field_condition
  have is_unit_of_matrix_base_change : (Y ^ n + paired_bivariate_polynomial c).map (mapRingHom (compatible_sections_subring.value_1 o)) =
      Y ^ n + paired_bivariate_polynomial fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_coordinate_polynomial_1]
    rfl
  rw [is_unit_of_matrix_base_change]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.eq_zero_of_degree_lt_and_eval_zero ?_ ?_
  · have eva_108 := hP.monic.ne_zero
    have exists_weighted_homogeneous_monic_relation : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree eva_108, log_height_nat_cast_le_finrank_mul o, degree_X_pow]) eva_108
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree eva_108, log_height_nat_cast_le_finrank_mul o] at this
    rw [log_height_nat_cast_le_finrank_mul o, show Y ^ n + paired_bivariate_polynomial (fun p => (c p).1 o) - G₀ o =
      paired_bivariate_polynomial (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (paired_polynomial_degree_lt _) exists_weighted_homogeneous_monic_relation)
  · have key := eval_paired_polynomial_1 (fun p => (c p).1 o) _ (hs0 o)
    have co_mul_vec_eq_map_of_real_mul_vec := hc o
    simp only [map_neg, map_pow, aeval_map_labelled_polynomial, aeval_map_monomial_triple] at co_mul_vec_eq_map_of_real_mul_vec
    rw [← co_mul_vec_eq_map_of_real_mul_vec] at key
    have h1 : monomial_triple (e o) la 0 ^ n * aevalAeval (triple_invariant (monomial_triple (e o) la)) (ternary_expression (monomial_triple (e o) la))
        (Y ^ n + paired_bivariate_polynomial fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, ternary_expression, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [monomial_triple]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem monomial_mem_pair_generated_subring (hg : 2 ≤ g) (he : ∀ o, (X o).BoundedSectionGenerators (J o) (e o))
    (h : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G) (a : Fin (dimension_degree_bound g d)) :
    (fun o => e o a / monomial_triple (e o) la 0) ∈ pair_generated_subring (fun o => (X o).F) J
      (fun o => triple_invariant (monomial_triple (e o) la)) fun o => ternary_expression (monomial_triple (e o) la) := by
  classical
  obtain ⟨G, -, h_loc_2815, hG⟩ := exists_labelled_polynomial_1 hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at h_loc_2815
  have hs0 : ∀ o, monomial_triple (e o) la 0 ≠ 0 := fun o => (hG o).local_factor_congruence.1
  have com_102 : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * lift_bivariate_polynomial_2 la (n - 1) (derivative G)).map
      (compatible_sections_subring.value_1 o)) = monomial_triple (e o) la 0 ^ n * (e o a / monomial_triple (e o) la 0 *
        aevalAeval (triple_invariant (monomial_triple (e o) la)) (ternary_expression (monomial_triple (e o) la))
          (derivative (G.map (mapRingHom (compatible_sections_subring.value_1 o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [eval_transform_eq_monomial_substitution, ← derivative_map,
      ((h_loc_2815.map _).derivative_coeff_bound).subset_polynomial_expansion (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact mul_pow_mul_eq_pow_mul_div (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * lift_bivariate_polynomial_2 la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (homogeneous_bivariate_transform la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := compatible_sections_subring.homogeneous_substitution_degree_2 e (fun o => hn ▸ (he o).matrix_condition_4)
    (fun p : PairedCoordinateIndices n => paired_coordinate_polynomial la n p) _ (fun p => homogeneous_index_polynomial la p) hΨ (fun o => by
      obtain ⟨A, valuation_test_element, h_loc_14065, hA⟩ := (hG o).exists_separable_polynomial_relation hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at valuation_test_element h_loc_14065
      rw [com_102, hA]
      simp only [triple_invariant, ternary_expression]
      rw [← h_loc_14065.subset_polynomial_expansion (hs0 o)]
      simpa only [aeval_map_monomial_triple, monomial_triple] using
        homogeneous_monomial_family A (coeff_eq_zero_of_degree_lt valuation_test_element) (monomial_triple (e o) la))
  refine ⟨paired_bivariate_polynomial c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [eval_section_eq_aeval_aeval, ← derivative_map]
    exact (hG o).local_factor_congruence.2.1
  · rw [eval_section_eq_aeval_aeval, eval_section_eq_aeval_aeval, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← com_102, hc o, map_coordinate_polynomial_1, eval_paired_polynomial_1 _ _ (hs0 o)]
    simp only [aeval_map_monomial_triple]
    rfl

theorem monomial_triple_mem_pair_generated_subring (hg : 2 ≤ g) (he : ∀ o, (X o).BoundedSectionGenerators (J o) (e o))
    (h : ∀ o, ∃ G, (X o).labelled_polynomial_condition (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c' + 1)) :
    (fun o => triple_invariant (monomial_triple (e o) la')) ∈ pair_generated_subring (fun o => (X o).F) J
        (fun o => triple_invariant (monomial_triple (e o) la)) (fun o => ternary_expression (monomial_triple (e o) la)) ∧
      (fun o => ternary_expression (monomial_triple (e o) la')) ∈ pair_generated_subring (fun o => (X o).F) J
        (fun o => triple_invariant (monomial_triple (e o) la)) fun o => ternary_expression (monomial_triple (e o) la) := by
  have hs0 : ∀ o, monomial_triple (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.local_factor_congruence.1
  have hw : ∀ k, (fun o => monomial_triple (e o) la' k / monomial_triple (e o) la 0) ∈ pair_generated_subring
      (fun o => (X o).F) J (fun o => triple_invariant (monomial_triple (e o) la)) (fun o => ternary_expression (monomial_triple (e o) la)) := by
    intro k
    have : (fun o => monomial_triple (e o) la' k / monomial_triple (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / monomial_triple (e o) la 0 := by
      funext o
      simp [monomial_triple, labelled_family_value, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (monomial_mem_pair_generated_subring hg he h a)
  have hq : ∀ k k', (fun o => monomial_triple (e o) la' k / monomial_triple (e o) la' k') =
      fun o => monomial_triple (e o) la' k / monomial_triple (e o) la 0 / (monomial_triple (e o) la' k' / monomial_triple (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [triple_invariant, hq] using pair_generated_subring.local_integrality_bound (hw 1) (hw 0),
    by simpa only [ternary_expression, hq] using pair_generated_subring.local_integrality_bound (hw 2) (hw 0)⟩

end w_arith.scalar_extension_condition_1
