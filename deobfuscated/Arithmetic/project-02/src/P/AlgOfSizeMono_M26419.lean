module
public import P.MaxEntryValuationLtInverseBound_M11831
public import P.MvPolynomialMulBoundedAdd_M50436

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace finite_place_bound_2
open MvPolynomial w_arith.V.EffectiveForm_1

variable {E ι : Type} [Field E] {r : ℕ}

abbrev polynomial_family_space (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def weighted_pair_coefficient (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : polynomial_family_space r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def specialise_1 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ polynomial_family_space r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (weighted_pair_coefficient ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (polynomial_family_space r ι)).toRingEquiv.toRingHom

theorem specialise_inl_var (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    specialise_1 ℓ P (X (.inl i)) = X i := by
  simp [specialise_1, sumAlgEquiv_X_inl]

theorem specialise_var_inr (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : polynomial_family_space r ι) :
    specialise_1 ℓ P (X (.inr a)) = C (weighted_pair_coefficient ℓ P a) := by
  simp [specialise_1, sumAlgEquiv_X_inr]

variable [Fintype ι]

def universal_ternary_form (j : Fin r) : MvPolynomial (ι ⊕ polynomial_family_space r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def indexed_monomial_polynomial (t : ι → ℕ) : MvPolynomial (ι ⊕ polynomial_family_space r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ polynomial_family_space r ι) ℤ) * X (.inl i)

def indexed_monomial_polynomial_1 (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ polynomial_family_space r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, universal_ternary_form j ^ α j) * indexed_monomial_polynomial t ^ k

theorem specialise_eq_sum_monomials (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    rational_shadow_estimate ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, gram_form_eq_quadratic_of_sum ℓ j ^ α j) * label_polynomial t ^ k := by
  rw [rational_shadow_estimate, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem specialise_indexed_monomial_polynomial (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    specialise_1 ℓ P (indexed_monomial_polynomial_1 P t) = rational_shadow_estimate ℓ P t := by
  have hf : ∀ j, specialise_1 ℓ P (universal_ternary_form j) = gram_form_eq_quadratic_of_sum ℓ j := fun j => by
    simp [universal_ternary_form, gram_form_eq_quadratic_of_sum, specialise_inl_var, specialise_var_inr, weighted_pair_coefficient]
  have hg : specialise_1 ℓ P (indexed_monomial_polynomial t) = label_polynomial t := by
    simp [indexed_monomial_polynomial, label_polynomial, specialise_inl_var]
  rw [specialise_eq_sum_monomials]
  simp only [indexed_monomial_polynomial_1, map_sum, map_mul, map_prod, map_pow, specialise_var_inr, hf, hg]
  rfl

theorem indexed_monomial_coeff_expansion (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (rational_shadow_estimate ℓ P t).coeff β =
      aeval (weighted_pair_coefficient ℓ P) ((sumAlgEquiv ℤ ι (polynomial_family_space r ι) (indexed_monomial_polynomial_1 P t)).coeff β) := by
  rw [← specialise_indexed_monomial_polynomial]
  exact coeff_map _ _ _

private theorem exponent_le_total_degree_of_mem_support {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem card_support_le_of_homogeneous {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (exponent_le_total_degree_of_mem_support (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (exponent_le_total_degree_of_mem_support (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem bounded_coordinate_polynomial_1 {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    Bounded_1 (m + 2) (universal_ternary_form (ι := ι) j) := by
  unfold universal_ternary_form
  refine local_field_condition.effective_form_bound_mono ?_ (number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two Finset.univ _ fun i _ =>
    number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (local_field_condition.degree_coeff_bound_variable _) (local_field_condition.degree_coeff_bound_variable _))
  rw [Finset.card_univ]
  omega

theorem bounded_monomial_family {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    Bounded_1 (2 * m + 1) (indexed_monomial_polynomial (r := r) t) := by
  unfold indexed_monomial_polynomial
  refine local_field_condition.effective_form_bound_mono ?_ (number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two Finset.univ _ fun i _ =>
    number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (g := m) ?_ (local_field_condition.degree_coeff_bound_variable _))
  · rw [Finset.card_univ]
    omega
  · have h := local_field_condition.bounded_int_const (σ := ι ⊕ polynomial_family_space r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem auxiliary_index_card_le (m : ℕ) :
    1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m + (m + 1) ≤ (m + 2) ^ (m + 4) := by
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  obtain ⟨a, ha⟩ : ∃ a, (m + 2) ^ m = a + 1 := ⟨(m + 2) ^ m - 1, by have := Nat.one_le_pow m (m + 2) (by omega); omega⟩
  have hX : 1 ≤ (m + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : a ≤ a * (m + 2) ^ 4 := Nat.le_mul_of_pos_right a hX
  have h5 : 1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ≤ (m + 2) ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  rw [pow_add, ha]
  rw [ha] at h1
  nlinarith

theorem bounded_of_degree_bounds {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_loc_13041 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    Bounded_1 ((m + 2) ^ (m + 4)) (indexed_monomial_polynomial_1 P t) := by
  refine local_field_condition.effective_form_bound_mono (auxiliary_index_card_le m) ?_
  unfold indexed_monomial_polynomial_1
  have h_loc_5629 : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      Bounded_1 (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, universal_ternary_form (ι := ι) j ^ α j) * indexed_monomial_polynomial t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have height_bound_prod : Bounded_1 (m * (m * (m + 2))) (∏ j ∈ α.support, universal_ternary_form (ι := ι) j ^ α j) := by
      refine local_field_condition.effective_form_bound_mono ?_ (local_field_condition.bounded_finset_prod α.support _ fun j _ =>
        local_field_condition.effective_form_bound_mono (Nat.mul_le_mul_right _ ((exponent_le_total_degree_of_mem_support hα j).trans (hPc k)))
          (number_field_absolute_value_comparison_1.bounded_pow_1 (bounded_coordinate_polynomial_1 hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have h_lt_654 : Bounded_1 (m * (2 * m + 1)) (indexed_monomial_polynomial (r := r) t ^ k) :=
      local_field_condition.effective_form_bound_mono (Nat.mul_le_mul_right _ hk') (number_field_absolute_value_comparison_1.bounded_pow_1 (bounded_monomial_family hι ht) k)
    exact number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (local_field_condition.degree_coeff_bound_variable _) height_bound_prod) h_lt_654
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      Bounded_1 (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, universal_ternary_form (ι := ι) j ^ α j) * indexed_monomial_polynomial t ^ k) :=
    fun k hk => local_field_condition.effective_form_bound_mono
      (Nat.add_le_add_left ((card_support_le_of_homogeneous (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two _ _ (h_loc_5629 k hk))
  refine local_field_condition.effective_form_bound_mono ?_ (number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two _ _ hinner)
  rw [Finset.card_range]
  omega

theorem total_degree_rational_shadow_le {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (h_loc_13041 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (rational_shadow_estimate ℓ P t).totalDegree ≤ 2 * m := by
  have complex_function_pairing : ∀ j, (gram_form_eq_quadratic_of_sum ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have h_lt_654 : (label_polynomial (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [specialise_eq_sum_monomials]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, gram_form_eq_quadratic_of_sum ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (complex_function_pairing j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (label_polynomial t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k h_lt_654).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, local_field_condition.effective_form_bound_mono h hb, hH⟩

theorem polynomial_family_coefficient_bound {G : ℕ → ℕ} (hG : Pol_100.is_adapted_family G) (B : FinitelyIndexedField) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_loc_13041 : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, Alg_102 m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, Alg_102 m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (rational_shadow_estimate ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, Alg_102 (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((rational_shadow_estimate ℓ P t).coeff β)) := by
  refine ⟨total_degree_rational_shadow_le ℓ P t h_loc_13041 hPc, fun β => ?_⟩
  have exists_homogeneous_specialization : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (auxiliary_index_card_le m)
  have hw : ∀ v, Alg_102 ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (weighted_pair_coefficient ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact alg_111 exists_homogeneous_specialization (hPs k α)
    · exact alg_111 exists_homogeneous_specialization (hℓ j i)
  refine (hG B _ (polynomial_family_space r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (polynomial_family_space r ι) (indexed_monomial_polynomial_1 P t)).coeff β, 1,
    local_field_condition.bounded_sum_equiv_coeff_2 (bounded_of_degree_bounds hr hι ht h_loc_13041 hPc) β, ?_, by simp, ?_⟩
  · simpa using local_field_condition.bounded_int_const (σ := polynomial_family_space r ι) (g := (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, indexed_monomial_coeff_expansion, ← aeval_algebraMap_apply]
    rfl

end finite_place_bound_2
end Corollaries_1.LogCotangent_1
