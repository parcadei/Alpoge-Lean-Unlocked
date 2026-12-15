import Mathlib
import P.FgAdjoinAndIsTranscendenceBasis_M51743

noncomputable section

namespace ExplicitBounds_1

open Polynomial

section
variable {R : Type} [CommRing R]

def independence_bound (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def paired_difference_degree_cutoff (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def bivariate_transform_coeff_matrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (independence_bound a N)) R := fun o c =>
  projective_coefficient
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun eventually_one_le_weighted_norm_sq => bivariate_polynomial_transform_6 G (indexed_bivariate_polynomial (exponent_of_fin (N - 1) (a * N) eventually_one_le_weighted_norm_sq)))
      (fun bounded_weighted_family_estimate => -(G * indexed_bivariate_polynomial (exponent_of_fin (2 * N) (2 * a * N) bounded_weighted_family_estimate))) c)
    (exponent_of_fin (3 * N) (3 * a * N) o)

def polynomial_coefficient_matrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (paired_difference_degree_cutoff a N)) R := fun o c =>
  projective_coefficient
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun complex_of_rooted_direction_system => indexed_bivariate_polynomial (exponent_of_fin (N - 1) (a * N) complex_of_rooted_direction_system) * G)
      (fun exists_residue_unit_generator => indexed_bivariate_polynomial (exponent_of_fin (N - 1) (a * N) exists_residue_unit_generator) * derivative G) c)
    (exponent_of_fin (2 * N) (2 * a * N) o)

theorem map_fin_add_cases {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem map_transform_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (bivariate_transform_coeff_matrix a N G).map φ = bivariate_transform_coeff_matrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, bivariate_transform_coeff_matrix]
  rw [← projective_coefficient_map]
  erw [map_fin_add_cases]
  simp only [map_bivariate_transform_1, map_indexed_bivariate_polynomial, Polynomial.map_neg, Polynomial.map_mul]

theorem map_relation_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (polynomial_coefficient_matrix a N G).map φ =
      polynomial_coefficient_matrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, polynomial_coefficient_matrix]
  rw [← projective_coefficient_map]
  erw [map_fin_add_cases]
  simp only [map_indexed_bivariate_polynomial, Polynomial.map_mul, derivative_map]

theorem paired_difference_coeff_formula (a N : ℕ) (G : R[X][X]) (v : Fin (independence_bound a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (bivariate_transform_coeff_matrix a N G).mulVec v o =
      projective_coefficient (bivariate_polynomial_transform_6 G (first_block_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * second_block_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (exponent_of_fin (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    bivariate_transform_coeff_matrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [bivariate_transform_coeff_matrix, Fin.addCases_left, Fin.addCases_right, first_block_polynomial, second_block_polynomial,
    bivariate_of_vector_1, bivariate_transform_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    projective_coefficient_add, projective_coeff_sum, projective_coefficient_neg, mul_left_comm G, projective_coefficient_const_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem paired_product_sum_coeff_formula (a N : ℕ) (G : R[X][X])
    (v : Fin (paired_difference_degree_cutoff a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (polynomial_coefficient_matrix a N G).mulVec v o =
      projective_coefficient (first_block_polynomial (N - 1) (a * N) (N - 1) (a * N) v * G +
          second_block_polynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (exponent_of_fin (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    polynomial_coefficient_matrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [polynomial_coefficient_matrix, Fin.addCases_left, Fin.addCases_right, first_block_polynomial,
    second_block_polynomial, bivariate_of_vector_1, Finset.sum_mul, mul_assoc, projective_coefficient_add, projective_coeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [projective_coefficient_const_mul, mul_comm]

end

private theorem bidegree_derivative {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : bidegree_le A T u) : bidegree_le (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative_coeff_bound.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem bidegree_transform_sub_mul (hG : bidegree_le N (a * N) G) {u w : K[X][X]}
    (hu : bidegree_le (N - 1) (a * N) u) (hw : bidegree_le (2 * N) (2 * a * N) w) :
    bidegree_le (3 * N) (3 * a * N) (bivariate_polynomial_transform_6 G u - G * w) := by
  have hg := hG.derivative_coeff_bound
  have hu' : bidegree_le (2 * N) (2 * a * N) (jacobian_corrected_partial_derivation G u) :=
    ((hg.mul hu.house_transform_le).mono (by omega) (by ring_nf; rfl)).fg_adjoin_and_is_transcendence_basis
      ((hG.house_transform_le.mul hu.derivative_coeff_bound).mono (by omega) (by ring_nf; rfl))
  have hg' : bidegree_le (2 * N) (2 * a * N) (jacobian_corrected_partial_derivation G (derivative G)) :=
    ((hg.mul hg.house_transform_le).mono (by omega) (by ring_nf; rfl)).fg_adjoin_and_is_transcendence_basis
      ((hG.house_transform_le.mul hg.derivative_coeff_bound).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).fg_adjoin_and_is_transcendence_basis
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).fg_adjoin_and_is_transcendence_basis
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem bidegree_mul_add_mul_derivative (hG : bidegree_le N (a * N) G) {x y : K[X][X]}
    (hx : bidegree_le (N - 1) (a * N) x) (hy : bidegree_le (N - 1) (a * N) y) :
    bidegree_le (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.derivative_coeff_bound).mono (by omega) (by ring_nf; rfl))

theorem transform_matrix_mul_vec_eq (hG : bidegree_le N (a * N) G)
    (v : Fin (independence_bound a N) → K) :
    (bivariate_transform_coeff_matrix a N G).mulVec v = 0 ↔
      bivariate_polynomial_triple_condition G (first_block_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (second_block_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_indexed_coeff_zero (bidegree_transform_sub_mul hG (left_block_degree_bound v)
      (right_block_degree_bound v)) fun o => ?_
    rw [← paired_difference_coeff_formula, h, Pi.zero_apply]
  · rw [paired_difference_coeff_formula, sub_eq_zero.mpr h, projective_coeff_zero, Pi.zero_apply]

theorem relation_of_mem_matrix_kernel (hG : bidegree_le N (a * N) G)
    (v : Fin (paired_difference_degree_cutoff a N) → K) :
    (polynomial_coefficient_matrix a N G).mulVec v = 0 ↔
      first_block_polynomial (N - 1) (a * N) (N - 1) (a * N) v * G +
        second_block_polynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_indexed_coeff_zero (bidegree_mul_add_mul_derivative hG (left_block_degree_bound v)
      (right_block_degree_bound v)) fun o => ?_
    rw [← paired_product_sum_coeff_formula, h, Pi.zero_apply]
  · rw [paired_product_sum_coeff_formula, h, projective_coeff_zero, Pi.zero_apply]

theorem rank_add_ker_finrank {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem two_le_finrank_of_independent_pair {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem one_le_finrank_of_mem_ne_zero {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem bivariate_degree_product_estimate :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      bidegree_le N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], bidegree_le (N - 1) (a * N) u → bidegree_le (2 * N) (2 * a * N) w →
        bivariate_polynomial_triple_condition (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        independence_bound a N ≤ ((bivariate_transform_coeff_matrix a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], bidegree_le (N - 1) (a * N) u →
        bidegree_le (2 * N) (2 * a * N) w →
        bivariate_polynomial_triple_condition (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((bivariate_transform_coeff_matrix a N G).map φ).rank + 2 ≤ independence_bound a N) ∧
      ((∀ x y : K[X][X], bidegree_le (N - 1) (a * N) x → bidegree_le (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        paired_difference_degree_cutoff a N ≤ ((polynomial_coefficient_matrix a N G).map φ).rank) ∧
      (∀ x y : K[X][X], bidegree_le (N - 1) (a * N) x → bidegree_le (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((polynomial_coefficient_matrix a N G).map φ).rank < paired_difference_degree_cutoff a N) := by
  intro a N R _ G K _ φ _ hG
  rw [map_transform_matrix, map_relation_matrix]
  set H := G.map (mapRingHom φ)
  have h_loc_23379 := rank_add_ker_finrank (bivariate_transform_coeff_matrix a N H)
  have h_loc_17463 := rank_add_ker_finrank (polynomial_coefficient_matrix a N H)
  have factor_of_mul_period_eq_zero : ∀ v, v ∈ LinearMap.ker (bivariate_transform_coeff_matrix a N H).mulVecLin ↔
      bivariate_polynomial_triple_condition H (first_block_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (second_block_polynomial (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, transform_matrix_mul_vec_eq hG]
  have exists_bounded_integer_matrix : ∀ v, v ∈ LinearMap.ker (polynomial_coefficient_matrix a N H).mulVecLin ↔
      first_block_polynomial (N - 1) (a * N) (N - 1) (a * N) v * H +
        second_block_polynomial (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, relation_of_mem_matrix_kernel hG]
  have hg := bidegree_derivative hG
  set g : Fin (independence_bound a N) → K :=
    paired_coeff_vector (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have h_mem_1427 : g ∈ LinearMap.ker (bivariate_transform_coeff_matrix a N H).mulVecLin := by
    refine (factor_of_mul_period_eq_zero g).mpr ?_
    rw [first_paired_coeff_vector _ hg, second_paired_coeff_vector _ zero_bivariate_degree_condition, bivariate_polynomial_triple_condition,
      bivariate_transform_derivative_eq_zero, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR eva_108 => ?_, fun h => ?_, fun x y hx hy hxy eva_108 => ?_⟩
  · have hle : LinearMap.ker (bivariate_transform_coeff_matrix a N H).mulVecLin ≤ K ∙ g := fun v wed_100 => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (left_block_degree_bound v) (right_block_degree_bound v) ((factor_of_mul_period_eq_zero v).mp wed_100)
      have e := paired_coeff_vector_inverse (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← paired_coeff_vector_scalar_mul] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (independence_bound a N) → K := paired_coeff_vector (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have wed_100 : p ∈ LinearMap.ker (bivariate_transform_coeff_matrix a N H).mulVecLin :=
      (factor_of_mul_period_eq_zero p).mpr (by rwa [first_paired_coeff_vector _ hu, second_paired_coeff_vector _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (paired_coeff_vector_injective hg zero_bivariate_degree_condition zero_bivariate_degree_condition zero_bivariate_degree_condition
          (h0.trans paired_coeff_vector_zero.symm)).1
      · have huw := paired_coeff_vector_injective (hg.bound_const_mul c) (zero_bivariate_degree_condition.bound_const_mul c) hu hw
          ((paired_coeff_vector_scalar_mul c _ _).symm.trans hc)
        rcases eva_108 with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := two_le_finrank_of_independent_pair _ wed_100 h_mem_1427 hli
    omega
  · have hbot : LinearMap.ker (polynomial_coefficient_matrix a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v wed_100 => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (left_block_degree_bound v) (right_block_degree_bound v) ((exists_bounded_integer_matrix v).mp wed_100)
      have e := paired_coeff_vector_inverse (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, paired_coeff_vector_zero] at e
      exact e.symm
    rw [hbot, finrank_bot] at h_loc_17463
    omega
  · set q : Fin (paired_difference_degree_cutoff a N) → K := paired_coeff_vector (N - 1) (a * N) (N - 1) (a * N) x y
    have wed_100 : q ∈ LinearMap.ker (polynomial_coefficient_matrix a N H).mulVecLin :=
      (exists_bounded_integer_matrix q).mpr (by rwa [first_paired_coeff_vector _ hx, second_paired_coeff_vector _ hy])
    have height_cons_one_le_sum : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := paired_coeff_vector_injective hx hy zero_bivariate_degree_condition zero_bivariate_degree_condition
        (h0.trans paired_coeff_vector_zero.symm)
      simp at eva_108
    have := one_le_finrank_of_mem_ne_zero _ wed_100 height_cons_one_le_sum
    omega

end ExplicitBounds_1
