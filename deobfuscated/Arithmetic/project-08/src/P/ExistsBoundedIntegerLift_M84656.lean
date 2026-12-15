module
public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def pair_decomposition_weight (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem coeff_weight_eq_sum (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : pair_decomposition_weight ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem sum_coeff_le_weight (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ pair_decomposition_weight ν p := by
  rw [coeff_weight_eq_sum hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem coeff_weight_nonneg (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ pair_decomposition_weight ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem pair_weight_zero_1 : pair_decomposition_weight ν (0 : R[X]) = 0 := by
  simp [pair_decomposition_weight]

private theorem pair_weight_monomial (hν : ν 0 = 0) (n : ℕ) (c : R) :
    pair_decomposition_weight ν (monomial n c) = ν c := by
  rw [coeff_weight_eq_sum hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem pair_weight_add_le (hν : ν 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : pair_decomposition_weight ν (p + q) ≤ pair_decomposition_weight ν p + pair_decomposition_weight ν q := by
  rw [coeff_weight_eq_sum hν support_add,
    coeff_weight_eq_sum hν (subset_union_left (s₂ := q.support)),
    coeff_weight_eq_sum hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact log_height_add_le_of_finrank_le _ _

private theorem pair_weight_sum_le (hν : ν 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    pair_decomposition_weight ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pair_decomposition_weight ν (f i) :=
  Finset.le_sum_of_subadditive (pair_decomposition_weight ν) pair_weight_zero_1.le (pair_weight_add_le hν log_height_add_le_of_finrank_le) s f

private theorem weight_mul_le_2 (hν : ν 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    pair_decomposition_weight ν (p * q) ≤ pair_decomposition_weight ν p * pair_decomposition_weight ν q := by
  have hpq : pair_decomposition_weight ν p * pair_decomposition_weight ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [pair_decomposition_weight]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (pair_weight_sum_le hν log_height_add_le_of_finrank_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (pair_weight_sum_le hν log_height_add_le_of_finrank_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [pair_weight_monomial hν]
  exact hmul _ _

end Weight

section h_arg_1481

private noncomputable def integer_height (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def integer_polynomial_height (p : ℤ[X]) : ℝ := pair_decomposition_weight integer_height p

private theorem multivariate_polynomial_map_zero : integer_height 0 = 0 := by simp [integer_height]

private theorem integer_weight_add_le_1 (a b : ℤ) : integer_height (a + b) ≤ integer_height a + integer_height b := by
  simp only [integer_height, Int.cast_add]; exact abs_add_le _ _

private theorem integer_weight_mul_le (a b : ℤ) : integer_height (a * b) ≤ integer_height a * integer_height b := by
  simp [integer_height, abs_mul]

private theorem integer_weight_nonneg_1 (a : ℤ) : 0 ≤ integer_height a := abs_nonneg _

private theorem polynomial_height_zero_1 : integer_polynomial_height 0 = 0 := pair_weight_zero_1

private theorem polynomial_height_nonneg_1 (p : ℤ[X]) : 0 ≤ integer_polynomial_height p :=
  coeff_weight_nonneg integer_weight_nonneg_1 p

private theorem polynomial_height_add_le_2 (p q : ℤ[X]) : integer_polynomial_height (p + q) ≤ integer_polynomial_height p + integer_polynomial_height q :=
  pair_weight_add_le multivariate_polynomial_map_zero integer_weight_add_le_1 p q

private theorem polynomial_height_mul_le_1 (p q : ℤ[X]) : integer_polynomial_height (p * q) ≤ integer_polynomial_height p * integer_polynomial_height q :=
  weight_mul_le_2 multivariate_polynomial_map_zero integer_weight_add_le_1 integer_weight_mul_le p q

private theorem polynomial_height_monomial (n : ℕ) (c : ℤ) : integer_polynomial_height (monomial n c) = |(c : ℝ)| :=
  pair_weight_monomial multivariate_polynomial_map_zero n c

private theorem polynomial_height_one : integer_polynomial_height 1 = 1 := by
  rw [← monomial_zero_one, polynomial_height_monomial]; simp

private theorem polynomial_height_unit_smul (u : ℤˣ) (p : ℤ[X]) : integer_polynomial_height (u • p) = integer_polynomial_height p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [integer_polynomial_height, pair_decomposition_weight, integer_height]

private theorem polynomial_height_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    integer_polynomial_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, integer_polynomial_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_height_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (polynomial_height_mul_le_1 _ _).trans (mul_le_mul_of_nonneg_left ih (polynomial_height_nonneg_1 _))

private theorem polynomial_height_det_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    integer_polynomial_height M.det ≤ ∏ j, ∑ i, integer_polynomial_height (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc integer_polynomial_height (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), integer_polynomial_height (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ polynomial_height_zero_1.le polynomial_height_add_le_2 _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, integer_polynomial_height (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [polynomial_height_unit_smul]; exact polynomial_height_prod_le _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, integer_polynomial_height (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, integer_polynomial_height (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => polynomial_height_nonneg_1 _

private theorem exponential_tail_sum_bound (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, integer_polynomial_height (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      pair_decomposition_weight integer_polynomial_height g := by
  classical
  simp only [apply_ite integer_polynomial_height, polynomial_height_zero_1]
  rw [← sum_filter, ← sum_image (f := fun t => integer_polynomial_height (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact sum_coeff_le_weight polynomial_height_zero_1 polynomial_height_nonneg_1 g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem sylvester_column_weight_bound (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, integer_polynomial_height (sylvester f g m n i j) ≤ pair_decomposition_weight integer_polynomial_height f + pair_decomposition_weight integer_polynomial_height g := by
  have hf := coeff_weight_nonneg polynomial_height_nonneg_1 f
  have hg := coeff_weight_nonneg polynomial_height_nonneg_1 g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [exponential_tail_sum_bound g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [exponential_tail_sum_bound f j m (m + n)]

private theorem resultant_height_bound (f g : ℤ[X][X]) (m n : ℕ) :
    integer_polynomial_height (resultant f g m n) ≤
      (pair_decomposition_weight integer_polynomial_height f + pair_decomposition_weight integer_polynomial_height g) ^ (m + n) := by
  refine (polynomial_height_det_le _).trans ?_
  calc ∏ j, ∑ i, integer_polynomial_height (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (pair_decomposition_weight integer_polynomial_height f + pair_decomposition_weight integer_polynomial_height g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => polynomial_height_nonneg_1 _)
          fun j _ => sylvester_column_weight_bound f g m n j
    _ = _ := by simp

end h_arg_1481

section Resultant

private theorem syzygy_vanishes_of_degree_lt {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have tan_101 : q = 0 := by
    by_contra eva_108
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at eva_108
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at eva_108
    have h1 := (natDegree_lt_iff_degree_lt eva_108).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, tan_101⟩
  rw [tan_101, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra eva_108
    have h1 := (natDegree_lt_iff_degree_lt eva_108).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem resultant_ne_zero_1 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have h_ne_zero_818 : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, h_loc_24619] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply wed_100
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val h_ne_zero_818
  obtain ⟨hp0, tan_101⟩ := syzygy_vanishes_of_degree_lt f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext tan_101))

end Resultant

section Bivariate

private noncomputable def bivariate_to_iterated_1 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def to_bivariate_polynomial : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem bivariate_iterated_round_trip (A : MvPolynomial (Fin 2) ℚ) : to_bivariate_polynomial (bivariate_to_iterated_1 ℚ A) = A := by
  have h : to_bivariate_polynomial.comp (bivariate_to_iterated_1 ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [to_bivariate_polynomial, bivariate_to_iterated_1])
      (fun i => by fin_cases i <;> simp [to_bivariate_polynomial, bivariate_to_iterated_1])
  exact congr($h A)

private theorem bivariate_to_iterated_roundtrip_1 (p : ℚ[X][X]) : bivariate_to_iterated_1 ℚ (to_bivariate_polynomial p) = p := by
  have h1 : ((bivariate_to_iterated_1 ℚ).toRingHom.comp to_bivariate_polynomial).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [to_bivariate_polynomial, bivariate_to_iterated_1]) (by simp [to_bivariate_polynomial, bivariate_to_iterated_1])
  have h2 : (bivariate_to_iterated_1 ℚ).toRingHom.comp to_bivariate_polynomial = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [to_bivariate_polynomial, bivariate_to_iterated_1])
  exact congr($h2 p)

private theorem bivariate_to_iterated_monomial_1 (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    bivariate_to_iterated_1 R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [bivariate_to_iterated_1, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem bivariate_to_iterated_eq_sum_2 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    bivariate_to_iterated_1 R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [bivariate_to_iterated_monomial_1]

private theorem nat_degree_bivariate_to_iterated_le (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (bivariate_to_iterated_1 R A).natDegree ≤ D := by
  rw [bivariate_to_iterated_eq_sum_2]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem iterated_height_le_sum_coeff (A : MvPolynomial (Fin 2) ℤ) :
    pair_decomposition_weight integer_polynomial_height (bivariate_to_iterated_1 ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [bivariate_to_iterated_eq_sum_2]
  refine (pair_weight_sum_le polynomial_height_zero_1 polynomial_height_add_le_2 _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [pair_weight_monomial polynomial_height_zero_1, polynomial_height_monomial]

private theorem bivariate_to_iterated_map_rat (A : MvPolynomial (Fin 2) ℤ) :
    bivariate_to_iterated_1 ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (bivariate_to_iterated_1 ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (bivariate_to_iterated_1 ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (bivariate_to_iterated_1 ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [bivariate_to_iterated_1])
      (fun i => by fin_cases i <;> simp [bivariate_to_iterated_1])
  exact congr($h A)

private theorem eval_iterated_eq_aeval {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (bivariate_to_iterated_1 ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (bivariate_to_iterated_1 ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [bivariate_to_iterated_1])
      (fun i => by fin_cases i <;> simp [bivariate_to_iterated_1])
  exact congr($h A)

private theorem common_divisor_is_unit {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ bivariate_to_iterated_1 ℚ A) (hB : d ∣ bivariate_to_iterated_1 ℚ B) : IsUnit d := by
  have hu : IsUnit (to_bivariate_polynomial d) :=
    h (by simpa [bivariate_iterated_round_trip] using map_dvd to_bivariate_polynomial hA)
      (by simpa [bivariate_iterated_round_trip] using map_dvd to_bivariate_polynomial hB)
  simpa [bivariate_to_iterated_roundtrip_1] using hu.map (bivariate_to_iterated_1 ℚ)

private theorem iterated_polynomial_dvd_cancel {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : bivariate_to_iterated_1 ℚ B ∣ bivariate_to_iterated_1 ℚ A * q) : bivariate_to_iterated_1 ℚ B ∣ q := by
  have h1 : B ∣ A * to_bivariate_polynomial q := by
    simpa [bivariate_iterated_round_trip] using map_dvd to_bivariate_polynomial hq
  simpa [bivariate_to_iterated_roundtrip_1] using map_dvd (bivariate_to_iterated_1 ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem exists_bounded_integer_lift {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : bivariate_height_bound_1 H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz h_mem_2001 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact h_mem_2001 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem card_support_le_of_homogeneous {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ D) : A.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin 2 →₀ ℕ => (s 0, s 1))
    (t := range (D + 1) ×ˢ range (D + 1))
    (by
      intro s hs
      simp only [Finset.mem_coe, mem_product, mem_range] at hs ⊢
      exact ⟨Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0 hs).trans (hA 0)),
        Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hs).trans (hA 1))⟩)
    (by
      intro s _ t _ hst
      simp only [Prod.mk.injEq] at hst
      ext i
      fin_cases i
      · exact hst.1
      · exact hst.2)
  simpa [sq] using h

theorem multivariate_polynomial_estimate_29 : number_field_norm_condition_18 := by
  intro A B D H hH hAB hAD hBD h_le_1613 h_lt_921
  obtain ⟨A', hA', hAs, h_loc_13737⟩ := exists_bounded_integer_lift h_le_1613
  obtain ⟨B', hB', hBs, hBc⟩ := exists_bounded_integer_lift h_lt_921
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : bivariate_to_iterated_1 ℚ A = (bivariate_to_iterated_1 ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', bivariate_to_iterated_map_rat]
  have hb : bivariate_to_iterated_1 ℚ B = (bivariate_to_iterated_1 ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', bivariate_to_iterated_map_rat]
  have ham : (bivariate_to_iterated_1 ℚ A).natDegree = (bivariate_to_iterated_1 ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have dedekind_bound_of_eliminant : (bivariate_to_iterated_1 ℚ B).natDegree = (bivariate_to_iterated_1 ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (bivariate_to_iterated_1 ℚ A) (bivariate_to_iterated_1 ℚ B) (bivariate_to_iterated_1 ℤ A').natDegree
      (bivariate_to_iterated_1 ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (bivariate_to_iterated_1 ℤ A') (bivariate_to_iterated_1 ℤ B') (bivariate_to_iterated_1 ℤ A').natDegree
          (bivariate_to_iterated_1 ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have h_le_2157 : (bivariate_to_iterated_1 ℤ A').natDegree ≤ D := nat_degree_bivariate_to_iterated_le ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have h_loc_7657 : (bivariate_to_iterated_1 ℤ B').natDegree ≤ D := nat_degree_bivariate_to_iterated_le ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have h_lt_62 : pair_decomposition_weight integer_polynomial_height (bivariate_to_iterated_1 ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (iterated_height_le_sum_coeff A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => h_loc_13737 s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (card_support_le_of_homogeneous hAD)
    exact mul_le_mul_of_nonneg_right hcard h_ne_zero_173
  have hwB : pair_decomposition_weight integer_polynomial_height (bivariate_to_iterated_1 ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (iterated_height_le_sum_coeff B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (card_support_le_of_homogeneous hBD)
    exact mul_le_mul_of_nonneg_right hcard h_ne_zero_173
  refine ⟨resultant (bivariate_to_iterated_1 ℤ A') (bivariate_to_iterated_1 ℤ B') (bivariate_to_iterated_1 ℤ A').natDegree (bivariate_to_iterated_1 ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine resultant_ne_zero_1 (bivariate_to_iterated_1 ℚ A) (bivariate_to_iterated_1 ℚ B) (iterated_polynomial_dvd_cancel hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← bivariate_iterated_round_trip B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (bivariate_to_iterated_1 ℚ))
    · rw [ham, dedekind_bound_of_eliminant, hres, h0, map_zero]
  · change integer_polynomial_height _ ≤ _
    refine (resultant_height_bound _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (pair_decomposition_weight integer_polynomial_height (bivariate_to_iterated_1 ℤ A') + pair_decomposition_weight integer_polynomial_height (bivariate_to_iterated_1 ℤ B')) ^
          ((bivariate_to_iterated_1 ℤ A').natDegree + (bivariate_to_iterated_1 ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((bivariate_to_iterated_1 ℤ A').natDegree + (bivariate_to_iterated_1 ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (coeff_weight_nonneg polynomial_height_nonneg_1 _)
            (coeff_weight_nonneg polynomial_height_nonneg_1 _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y h_ne_zero_861 hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (bivariate_to_iterated_1 ℤ A').natDegree = 0 ∧ (bivariate_to_iterated_1 ℤ B').natDegree = 0
    · exfalso
      have h_loc_19945 := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have h_le_2881 := eq_C_of_natDegree_eq_zero (dedekind_bound_of_eliminant.trans hmn.2)
      have hcop : IsRelPrime ((bivariate_to_iterated_1 ℚ A).coeff 0) ((bivariate_to_iterated_1 ℚ B).coeff 0) := by
        intro d h_le_1245 h_loc_15222
        refine Polynomial.isUnit_C.mp (common_divisor_is_unit hAB ?_ ?_)
        · rw [h_loc_19945]; exact map_dvd Polynomial.C h_le_1245
        · rw [h_le_2881]; exact map_dvd Polynomial.C h_loc_15222
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((bivariate_to_iterated_1 ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← h_ne_zero_861, ← eval_iterated_eq_aeval, h_loc_19945, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((bivariate_to_iterated_1 ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← eval_iterated_eq_aeval, h_le_2881, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (bivariate_to_iterated_1 ℚ A) (bivariate_to_iterated_1 ℚ B)
        ham.le dedekind_bound_of_eliminant.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, eval_iterated_eq_aeval, eval_iterated_eq_aeval, h_ne_zero_861, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end Corollaries_1
