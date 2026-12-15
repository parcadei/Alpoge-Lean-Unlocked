module
public import P.RowDependenceOrExistsInvertibleMinor_M04981
public import P.ExistsHomogeneousDotProduct_M92768

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests.PolynomialRestriction_2

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.number_field_absolute_value_condition_33.mv_polynomial_integrality_condition Matrix

variable {N m : ℕ}

def equations {κ : Type} (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N) :
    κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)
  | .inl j => map C (f j)
  | .inr i => X (b i) - C (X i)

def presentation_relation {ν : Type} (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ) :
    Matrix (bounded_multiindices (Fin N) E) ((ν × bounded_multiindices (Fin N) D) ⊕ Unit) (MvPolynomial (Fin m) ℤ) :=
  fun e q => match q with
    | .inl q => (monomial (q.2 : Fin N →₀ ℕ) 1 * F q.1).coeff e
    | .inr _ => if (e : Fin N →₀ ℕ) = 0 then -1 else 0

theorem coeff_monomial_mul_map {R : Type} [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R) (s e : Fin N →₀ ℕ)
    (a : R) (F : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) :
    (monomial s a * map φ F).coeff e = a * φ ((monomial s 1 * F).coeff e) := by
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> simp [coeff_map]

theorem presentation_relation_coeff {ν R : Type} [Fintype ν] [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R)
    (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ)
    (v : (ν × bounded_multiindices (Fin N) D) ⊕ Unit → R) (e : bounded_multiindices (Fin N) E) :
    ((presentation_relation F D E).map φ *ᵥ v) e = (∑ j, exists_homogeneous_dot_product D (fun q => v (.inl q)) j * map φ (F j)).coeff e -
      if (e : Fin N →₀ ℕ) = 0 then v (.inr ()) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, presentation_relation, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, exists_homogeneous_dot_product, Finset.sum_mul, coeff_sum, coeff_monomial_mul_map]
  split_ifs <;> simp [mul_comm, sub_eq_add_neg]

theorem mul_coeff_zero_of_outside_bound {R : Type} [CommRing R] {p q : MvPolynomial (Fin N) R} {D g : ℕ}
    (hp : ∀ s ∈ p.support, s ∈ bounded_multiindices (Fin N) D) (hq : q.totalDegree ≤ g) {e : Fin N →₀ ℕ}
    (he : e ∉ bounded_multiindices (Fin N) (D + g)) : (p * q).coeff e = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra h
  apply he
  have h1 := hp _ (mem_support_iff.2 (left_ne_zero_of_mul h))
  have h2 := support_mem_bounded_multiindices hq (mem_support_iff.2 (right_ne_zero_of_mul h))
  rw [mem_bounded_multiindices_iff] at h1 h2 ⊢
  intro i
  have hx' : x.1 + x.2 = e := by simpa using hx
  rw [← hx', Finsupp.add_apply]
  exact Nat.add_le_add (h1 i) (h2 i)

theorem support_subset_bounded_multiindices {R ν : Type} [CommRing R] {D : ℕ} (c : ν × bounded_multiindices (Fin N) D → R) (j : ν) :
    ∀ s ∈ (exists_homogeneous_dot_product D c j).support, s ∈ bounded_multiindices (Fin N) D := by
  intro s hs
  by_contra h
  apply mem_support_iff.1 hs
  simp only [exists_homogeneous_dot_product, coeff_sum, coeff_monomial]
  exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun ht => absurd (ht ▸ t.2) h

theorem mv_polynomial_total_degree_map_le {R S σ : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

def integer_matrix_to_field : MvPolynomial (Fin m) ℤ →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
  (algebraMap (MvPolynomial (Fin m) ℚ) _).comp (map (Int.castRingHom ℚ))

theorem polynomial_relation_mem_ideal {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N}
    {r : MvPolynomial (Fin m) ℚ} (hr0 : r ≠ 0) (hr : rename b r ∈ number_field_absolute_value_condition_33.ideal_of_integer_polynomials ℚ f) :
    (1 : MvPolynomial (Fin N) (FractionRing (MvPolynomial (Fin m) ℚ))) ∈ Ideal.span (Set.range fun j =>
      map (integer_matrix_to_field (m := m)) (equations f b j)) := by
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set τ : Fin m → k := fun i => algebraMap (MvPolynomial (Fin m) ℚ) k (X i) with hτ
  set J := Ideal.span (Set.range fun j => map (integer_matrix_to_field (m := m)) (equations f b j))
  have hinr : ∀ i, X (b i) - C (τ i) ∈ J := fun i =>
    Ideal.subset_span ⟨.inr i, by simp [equations, integer_matrix_to_field, τ] <;> rfl⟩
  have hind : ∀ p : MvPolynomial (Fin m) k, rename b p - C (aeval τ p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact J.add_mem hp hq
    | mul_X p i hp =>
      have : rename b (p * X i) - C (aeval τ (p * X i)) =
          (rename b p - C (aeval τ p)) * X (b i) + C (aeval τ p) * (X (b i) - C (τ i)) := by
        simp only [map_mul, rename_X, aeval_X]; ring
      rw [this]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hinr i))
  have h_ne_zero_517 : map (algebraMap ℚ k) (rename b r) ∈ J := by
    have h1 := Ideal.mem_map_of_mem (map (algebraMap ℚ k) : MvPolynomial (Fin N) ℚ →+* _) hr
    rw [number_field_absolute_value_condition_33.ideal_of_integer_polynomials, Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨.inl j, ?_⟩
    show map integer_matrix_to_field (map C (f j)) = map (algebraMap ℚ k) (map (Int.castRingHom ℚ) (f j))
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    rw [RingHom.ext_int (integer_matrix_to_field.comp C) ((algebraMap ℚ k).comp (Int.castRingHom ℚ))]
  have h_loc_17938 : aeval τ r = algebraMap (MvPolynomial (Fin m) ℚ) k r := by
    have : (aeval τ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] k).toRingHom = algebraMap (MvPolynomial (Fin m) ℚ) k := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [eq_ratCast (algebraMap ℚ k), ← RingHom.comp_apply, eq_ratCast ((algebraMap _ k).comp C)]
      · simp [τ]
    exact DFunLike.congr_fun this r
  have eva_108 : aeval τ r ≠ 0 := by
    rw [h_loc_17938]; exact fun h => hr0 (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k (by rw [h, map_zero]))
  have hC : C (aeval τ r) ∈ J := by
    have h2 := hind (map (algebraMap ℚ k) r)
    rw [aeval_map_algebraMap, ← map_rename] at h2
    have := J.sub_mem h_ne_zero_517 h2
    rwa [sub_sub_cancel] at this
  have : (1 : MvPolynomial (Fin N) k) = C (aeval τ r)⁻¹ * C (aeval τ r) := by
    rw [← map_mul, inv_mul_cancel₀ eva_108, map_one]
  rw [this]
  exact J.mul_mem_left _ hC

theorem bounded_mono_2 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem equations_total_degree_le {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g : ℕ}
    (hg : m ≤ g) (hf : ∀ j, Bounded_1 g (f j)) (j : κ ⊕ Fin m) : (equations f b j).totalDegree ≤ g := by
  rcases j with j | i
  · exact (mv_polynomial_total_degree_map_le _ _).trans (hf j).1
  · have h1 : (X (b i) - C (X i) : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have : 1 ≤ g := by have := i.2; omega
    exact h1.trans this

theorem presentation_relation_bounded {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g D E : ℕ}
    (hf : ∀ j, Bounded_1 g (f j)) (e : bounded_multiindices (Fin N) E) (q : ((κ ⊕ Fin m) × bounded_multiindices (Fin N) D) ⊕ Unit) :
    Bounded_1 (g + 2) (presentation_relation (equations f b) D E e q) := by
  have L := bombieri_lang_height_conjecture_holds_1 (Fin m) (Fin m)
  have hC : ∀ (a : ℤ), a.natAbs ≤ 2 ^ g → Bounded_1 (g + 2) (C a : MvPolynomial (Fin m) ℤ) := fun a ha =>
    bounded_mono_2 (by omega) ((L g g 0 0).2.2.2.1 a ha)
  have h0 : Bounded_1 (g + 2) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 2) 0 0 0).2.1
  rcases q with ⟨j | i, s⟩ | _
  · simp only [presentation_relation, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_map]
      exact hC _ (nat_abs_coeff_le_of_unit_torus_bound (hf j) _)
    · exact h0
  · simp only [presentation_relation, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_sub, coeff_X', coeff_C]
      have hX : Bounded_1 (g + 1) (X i : MvPolynomial (Fin m) ℤ) := bounded_mono_2 (by omega) ((L 1 1 0 0).2.2.1 i)
      have h1 : Bounded_1 (g + 1) (1 : MvPolynomial (Fin m) ℤ) := by
        have := (L (g + 1) (g + 1) 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using this
      have h_loc_23187 : Bounded_1 (g + 1) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 1) 0 0 0).2.1
      have hA : Bounded_1 (g + 1) (if Finsupp.single (b i) 1 = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (1 : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      have hB : Bounded_1 (g + 1) (if (0 : Fin N →₀ ℕ) = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (X i : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      rw [sub_eq_add_neg]
      exact (L (g + 1) (g + 1) _ _).2.2.2.2.2.1 hA ((L (g + 1) (g + 1) _ 0).2.2.2.2.1 hB)
    · exact h0
  · simp only [presentation_relation]
    split_ifs
    · simpa using hC (-1) (by simp [Nat.one_le_two_pow])
    · exact h0

theorem degree_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g N m c : ℕ} (h : N + m + c ≤ g) :
    m + (G g + g + 1) ^ N + ((c + m) * (G g + 1) ^ N + 1) ≤ G^[7] g := by
  have h1 : G g ≤ G^[1] g := le_rfl
  have hg1 : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
  have h2 : G g + g ≤ G^[2] g := hG.lev_100 h1 hg1
  have h3 : G g + g + 1 ≤ G^[3] g := (hG.weight_lt_of_boundary_bound _).trans_le (hG.apply_le_iterate_succ h2)
  have hN : N ≤ G^[3] g := (by omega : N ≤ g).trans (hG.le_iterate_of_growth 3 g)
  have h4 : (G g + g + 1) ^ N ≤ G^[4] g := hG.pow_le_span_bounded_monomials h3 hN
  have h_loc_2751 : (G g + 1) ^ N ≤ G^[4] g := (Nat.pow_le_pow_left (by omega) N).trans h4
  have hc : c + m ≤ G^[4] g := (by omega : c + m ≤ g).trans (hG.le_iterate_of_growth 4 g)
  have h5 : (c + m) * (G g + 1) ^ N ≤ G^[5] g := hG.mat_101 hc h_loc_2751
  have abv_100 : (c + m) * (G g + 1) ^ N + 1 ≤ G^[6] g := (hG.weight_lt_of_boundary_bound _).trans_le (hG.apply_le_iterate_succ h5)
  have h_le_825 : m + (G g + g + 1) ^ N ≤ G^[6] g :=
    hG.up (hG.lev_100 ((by omega : m ≤ g).trans (hG.le_iterate_of_growth 4 g)) h4) (by norm_num)
  exact hG.up (hG.lev_100 h_le_825 abv_100) (by norm_num)

public theorem polynomial_support_estimate_4 : integral_multivariate_condition_1 := by
  intro G hG lin g N m κ _ f b hcard hf ⟨r, hr0, hr⟩
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set F := equations f b with h_loc_13165
  set coordinate_bound_of_growth : κ ⊕ Fin m → MvPolynomial (Fin N) k := fun j => map (integer_matrix_to_field (m := m)) (F j) with h_inj_122
  have h_loc_23264 : ∀ j, (F j).totalDegree ≤ g := equations_total_degree_le (by omega) hf
  have h_le_6216 : ∀ j, (coordinate_bound_of_growth j).totalDegree ≤ g := fun j => (mv_polynomial_total_degree_map_le _ _).trans (h_loc_23264 j)
  obtain ⟨a, -, c, hc, h_mem_1902⟩ := lin.2.2.2.2.1 g k (Fin N) (κ ⊕ Fin m) coordinate_bound_of_growth 1 1
    (by simp only [Fintype.card_fin, Fintype.card_sum]; omega) h_le_6216 (by simp)
    ⟨0, by simpa using polynomial_relation_mem_ideal hr0 hr⟩
  simp only [one_pow, mul_one, totalDegree_one, zero_add] at hc h_mem_1902
  set D := G g with hD
  obtain ⟨⟨Q, hQ⟩, h_le_1333⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) (Finset.univ.biUnion fun j => (c j).support.image fun e => (c j).coeff e)
  have hint : ∀ j e, IsLocalization.IsInteger (MvPolynomial (Fin m) ℚ) (Q • (c j).coeff e) := by
    intro j e
    by_cases he : e ∈ (c j).support
    · exact h_le_1333 _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩)
    · rw [notMem_support_iff.1 he, smul_zero]; exact ⟨0, map_zero _⟩
  choose y hy using hint
  set c' : κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℚ) :=
    fun j => ∑ e ∈ (c j).support, monomial e (y j e) with hc'
  have h_le_3739 : ∀ j, (c' j).totalDegree ≤ D := by
    intro j
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (le_totalDegree he).trans (h_mem_1902 j)
  have h_loc_11867 : ∀ j, map (algebraMap _ k) (c' j) = C (algebraMap _ k Q) * c j := by
    intro j
    conv_rhs => rw [← support_sum_monomial_coeff (c j)]
    simp only [hc', map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, hy, Algebra.smul_def]
  have h_irred_35 : ∀ j, map (algebraMap _ k) (map (number_field_absolute_value_condition_33.map_int_coefficients ℚ) (F j)) = coordinate_bound_of_growth j := by
    intro j
    simp only [h_inj_122, MvPolynomial.map_map]
    rfl
  have hident : ∑ j, c' j * map (number_field_absolute_value_condition_33.map_int_coefficients ℚ) (F j) = C Q := by
    apply map_injective _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k)
    simp only [map_sum, map_mul, h_loc_11867, h_irred_35, map_C, mul_assoc, ← Finset.mul_sum, ← hc, mul_one]
  set v : ((κ ⊕ Fin m) × bounded_multiindices (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℚ :=
    fun q => match q with
      | .inl q => indexed_coefficients D c' q
      | .inr _ => Q with wed_100
  have h_ne_zero_17 : exists_homogeneous_dot_product D (fun q => v (.inl q)) = c' := reconstruct_from_indexed_coefficients h_le_3739
  have exists_det_difference_representation : (presentation_relation F D (D + g)).map (number_field_absolute_value_condition_33.map_int_coefficients ℚ) *ᵥ v = 0 := by
    funext e
    rw [presentation_relation_coeff, Pi.zero_apply, h_ne_zero_17, hident, coeff_C]
    split_ifs with h1 h2 h2
    · simp [wed_100]
    · exact absurd h1.symm h2
    · exact absurd h2 (Ne.symm h1)
    · simp
  have h_loc_18716 : number_field_absolute_value_condition_33.projective_point_field_condition (G^[7] g) (presentation_relation F D (D + g)) := by
    refine ⟨?_, fun e q => bounded_mono_2 ?_ (presentation_relation_bounded hf e q)⟩
    · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, card_bounded_multiindices,
        Fintype.card_unit]
      exact degree_cost_le_iterate hG hcard
    · exact (hG.add_two_le_majorant_1 g).trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
  obtain ⟨M', B, hB, hAB, h_loc_25014⟩ := lin.1 (G^[7] g) (Fin m) _ _ (presentation_relation F D (D + g)) h_loc_18716
  obtain ⟨z, hz⟩ := h_loc_25014 ℚ trivial (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit v exists_det_difference_representation
  have h_ne_zero_368 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  obtain ⟨l, hl⟩ : ∃ l, B (.inr ()) l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h := congrFun hz (.inr ())
    simp [Matrix.mulVec, dotProduct, hcon, wed_100] at h
    exact h_ne_zero_368 h.symm
  refine ⟨B (.inr ()) l, hl, bounded_mono_2 ?_ (hB.2 _ _), ?_⟩
  · rw [← Function.iterate_succ_apply' G 7 g]
    exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
  set w : ((κ ⊕ Fin m) × bounded_multiindices (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℤ := fun q => B q l with hw
  have h_loc_2200 : ∀ e, (presentation_relation F D (D + g) *ᵥ w) e = 0 := fun e => by
    have := congrFun (congrFun hAB e) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hw] using this
  set P := ∑ j, exists_homogeneous_dot_product D (fun q => w (.inl q)) j * F j with h_loc_20177
  have hP : P = C (w (.inr ())) := by
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_C]
    by_cases he : e ∈ bounded_multiindices (Fin N) (D + g)
    · have h1 := presentation_relation_coeff (RingHom.id _) F D (D + g) w ⟨e, he⟩
      simp only [RingHom.coe_id, Matrix.map_id, MvPolynomial.map_id] at h1
      rw [h_loc_2200] at h1
      have h2 := sub_eq_zero.1 h1.symm
      rw [← h_loc_20177] at h2
      rw [h2]
      by_cases h0 : e = 0 <;> simp [h0, eq_comm]
    · have h0 : e ≠ 0 := fun h => he (h ▸ mem_bounded_multiindices_iff.2 fun i => Nat.zero_le _)
      rw [ite_eq_right_iff.2 fun h => absurd h.symm h0, h_loc_20177, coeff_sum]
      exact Finset.sum_eq_zero fun j _ => mul_coeff_zero_of_outside_bound (support_subset_bounded_multiindices _ j) (h_loc_23264 j) he
  let ψ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ) →+* MvPolynomial (Fin N) ℤ :=
    eval₂Hom (rename b).toRingHom X
  have h_loc_5758 : ∀ a, ψ (C a) = rename b a := fun a => eval₂Hom_C _ _ _
  have h_loc_21136 : ∀ j, ψ (F (.inl j)) = f j := by
    intro j
    show eval₂ (rename b).toRingHom X (map C (f j)) = f j
    rw [eval₂_map, RingHom.ext_int ((rename b).toRingHom.comp C) C, eval₂_eta]
  have h_loc_4689 : ∀ i, ψ (F (.inr i)) = 0 := by
    intro i
    show eval₂ (rename b).toRingHom X (X (b i) - C (X i)) = 0
    simp
  rw [← h_loc_5758, ← hP, h_loc_20177, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul]
  rcases j with j | i
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, (h_loc_21136 j).symm⟩)
  · rw [h_loc_4689 i, mul_zero]; exact zero_mem _

end w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests.PolynomialRestriction_2
