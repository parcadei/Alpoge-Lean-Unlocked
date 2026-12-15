import P.CharacteristicPhaseAction_M55994

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial

variable {K : Type} [Field K]

private abbrev variable_translation {σ : Type} (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun l => C (a l) + X l

private def coefficient_polynomial {n : ℕ} (β : Fin n →₀ ℕ) (q : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial K :=
  ∑ j ∈ q.support, Polynomial.monomial j ((q.coeff j).coeff β)

private theorem coeff_extract_polynomial {n : ℕ} (β : Fin n →₀ ℕ)
    (q : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (coefficient_polynomial β q).coeff j = (q.coeff j).coeff β := by
  classical
  simp only [coefficient_polynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    rw [h]
    rfl

private theorem coefficient_transform_add {n : ℕ} (β : Fin n →₀ ℕ)
    (p q : Polynomial (MvPolynomial (Fin n) K)) :
    coefficient_polynomial β (p + q) = coefficient_polynomial β p + coefficient_polynomial β q := by
  ext j
  simp [coeff_extract_polynomial]

private theorem coeff_projection_monomial {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) (r : MvPolynomial (Fin n) K) :
    coefficient_polynomial β (Polynomial.monomial j r) = Polynomial.monomial j (r.coeff β) := by
  ext k
  rw [coeff_extract_polynomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs <;> simp

private theorem coeff_projection_taylor {n : ℕ} (β : Fin n →₀ ℕ) (c : K)
    (q : Polynomial (MvPolynomial (Fin n) K)) :
    coefficient_polynomial β (Polynomial.taylor (C c) q) = Polynomial.taylor c (coefficient_polynomial β q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coefficient_transform_add, coefficient_transform_add, hp, hq, map_add]
  | monomial j r =>
    rw [coeff_projection_monomial, Polynomial.taylor_monomial, Polynomial.taylor_monomial]
    ext k
    have ten_101 : (Polynomial.X + Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) K)) ^ j =
        ((Polynomial.X + Polynomial.C c) ^ j).map (C : K →+* MvPolynomial (Fin n) K) := by
      simp [Polynomial.map_pow]
    rw [coeff_extract_polynomial, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ten_101,
      Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private theorem fin_succ_equiv_translation {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (c : K)
    (a : Fin n → K) :
    finSuccEquiv K n (variable_translation (Fin.cons c a : Fin (n + 1) → K) f) =
      Polynomial.taylor (C c) ((finSuccEquiv K n f).map (variable_translation a).toRingHom) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply, Polynomial.taylor_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.taylor_mul, hp]
    refine congrArg (HMul.hMul _) ?_
    induction i using Fin.cases with
    | zero => simp [Polynomial.taylor_X, add_comm, finSuccEquiv_apply]
    | succ j => simp [Polynomial.taylor_C, finSuccEquiv_apply]

private theorem degree_cons {n : ℕ} (k : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.cons k β).degree = k + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

private theorem eq_zero_of_grid_multiplicity (A : Finset K) (n : ℕ) : ∀ (d t : ℕ) (f : MvPolynomial (Fin n) K),
    f.totalDegree ≤ d → n * d < A.card * t →
    (∀ a : Fin n → K, (∀ l, a l ∈ A) → ∀ b ∈ (variable_translation a f).support, t ≤ b.degree) → f = 0 := by
  induction n with
  | zero =>
    intro d t f _ hdt h_loc_11950
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hdt
      · exact h
    by_contra hf
    have hx : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [eq_C_of_isEmpty f, h0, map_zero]
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ (variable_translation (fun l => l.elim0) f).support := by
      rw [eq_C_of_isEmpty f]
      simpa [variable_translation] using hx
    have := h_loc_11950 (fun l => l.elim0) (fun l => l.elim0) 0 h0
    simp at this
    omega
  | succ n ih =>
    intro d t f exists_weighted_homogeneous_monic_relation hdt h_loc_11950
    by_contra hf
    set P := finSuccEquiv K n f with h_loc_20177
    have hP : P ≠ 0 := fun h => hf ((finSuccEquiv K n).injective (by rw [map_zero]; exact h))
    set e := P.natDegree with he
    have hg : P.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have has_independent_restrictions : (P.coeff e).totalDegree + e ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f e hg
    have h_ne_zero_1198 : 0 < A.card := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · simp [h] at hdt
      · exact h
    set q := e / A.card with hq
    apply hg
    refine ih (d - e) (t - q) (P.coeff e) (by omega) ?_ ?_
    · have h1 : A.card * q ≤ e := Nat.mul_div_le e A.card
      have h2 : n * (d - e) ≤ n * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : A.card * (t - q) = A.card * t - A.card * q := mul_tsub _ _ _
      have h4 : (n + 1) * d = n * d + d := by ring
      omega
    · intro a ha β hβ
      by_contra hlt
      rw [not_le] at hlt
      set s := β.degree with hs
      set Q := P.map (variable_translation a).toRingHom with hQ
      set h := coefficient_polynomial β Q with hh
      have hcoeff : ∀ j, h.coeff j = (variable_translation a (P.coeff j)).coeff β := by
        intro j
        rw [hh, coeff_extract_polynomial, hQ, Polynomial.coeff_map]
        rfl
      have eva_108 : h ≠ 0 := by
        intro h0
        have := hcoeff e
        rw [h0, Polynomial.coeff_zero] at this
        exact (mem_support_iff.mp hβ) this.symm
      have h_le_2070 : h.natDegree ≤ e := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]
        rfl
      have h_loc_2456 : ∀ c ∈ A, t - s ≤ h.rootMultiplicity c := by
        intro c hc
        rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
        refine Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero _ _).not.mpr eva_108) ?_
        intro k hk
        rw [hh, ← coeff_projection_taylor, coeff_extract_polynomial, hQ, ← fin_succ_equiv_translation,
          finSuccEquiv_coeff_coeff]
        by_contra matrix_comparison_of_local_data
        have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, (Fin.cons c a : Fin (n + 1) → K) l ∈ A := by
          intro l
          induction l using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using ha j
        have := h_loc_11950 _ exists_ad_nilpotent_eigenvector_of_row_pairings (Finsupp.cons k β) (mem_support_iff.mpr matrix_comparison_of_local_data)
        rw [degree_cons] at this
        omega
      have hroots : (t - s) • A.val ≤ h.roots := by
        classical
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_nsmul, Polynomial.count_roots]
        by_cases hc : c ∈ A
        · rw [Multiset.count_eq_one_of_mem A.nodup hc, mul_one]
          exact h_loc_2456 c hc
        · rw [Multiset.count_eq_zero.mpr hc, mul_zero]
          exact Nat.zero_le _
      have hcard := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' h)
      rw [Multiset.card_nsmul, Finset.card_val] at hcard
      have hle : t - s ≤ q := (Nat.le_div_iff_mul_le h_ne_zero_1198).mpr (by omega)
      omega

theorem polynomial_vanishing_hypothesis_holds : polynomial_vanishing_hypothesis := by
  intro K ι _ _ A d t f exists_weighted_homogeneous_monic_relation hdt h_loc_11950
  classical
  let σ := Fintype.equivFin ι
  have key := eq_zero_of_grid_multiplicity A (Fintype.card ι) d t (rename σ f)
    ((totalDegree_rename_le _ _).trans exists_weighted_homogeneous_monic_relation) hdt ?_
  · exact rename_injective σ σ.injective (by rw [key, map_zero])
  · intro a ha b hb
    have hshift : variable_translation a (rename σ f) = rename σ (variable_translation (fun l => a (σ l)) f) := by
      simp only [variable_translation, aeval_rename]
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g f) (funext fun l => by simp [rename_X])
    rw [hshift, support_rename_of_injective σ.injective] at hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.degree_mapDomain]
    exact h_loc_11950 _ (fun l => ha _) b' hb'

end w_arith.FixedDegree_1
