import P.PolynomialSizeBounds_M30886
import P.DvdPowTotalDegree_M90843

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V
open w_arith.V.EffectiveForm_1 (Bounded_1)

private theorem total_degree_prod_pow_le_1 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem dvd_pow_of_is_unit_localization {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem map_eval_eq_nested_eval {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      eval_nested_mv_polynomial (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, eval_nested_mv_polynomial, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem bounded_denominator_substitution {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hden : Bounded_1 g den)
    (hP : Bounded_1 g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (eval_nested_mv_polynomial c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R) (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (eval_nested_mv_polynomial c' x den) → IsUnit (eval_nested_mv_polynomial c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤ (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        eval_nested_mv_polynomial (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        eval_nested_mv_polynomial (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set h_loc_14197 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with h_diff_43
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) h_loc_14197 den with h_arg_11332
  have h_loc_9622 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = eval_nested_mv_polynomial (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    map_eval_eq_nested_eval den h_loc_14197 k
  have h_mem_842 : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = eval_nested_mv_polynomial (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, h_loc_9622]
    congr 1
    simp
  by_cases has_matrix_derivative_at_ratio : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← h_mem_842, has_matrix_derivative_at_ratio, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have h_le_5837 : d.totalDegree ≤ g := by
    rw [h_arg_11332, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (total_degree_prod_pow_le_1 h_loc_14197 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [h_loc_14197, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have entry_bound_and_exists_pullback : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := entry_bound_and_exists_pullback.exists_right_inv
  have h_loc_23092 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← h_loc_9622]; exact entry_bound_and_exists_pullback)
  obtain ⟨n0, form_nonneg_of_mem⟩ := dvd_pow_of_is_unit_localization has_matrix_derivative_at_ratio h_loc_23092
  have h1 := dvd_pow_total_degree has_matrix_derivative_at_ratio form_nonneg_of_mem
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, wed_100⟩ := h1
  have h_le_5790 : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ wed_100.symm) has_matrix_derivative_at_ratio).trans h_le_5837
  set h_loc_17097 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with h_loc_554
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, h_loc_17097 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with h_arg_11181
  have h_loc_18735 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        eval_nested_mv_polynomial (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (h_loc_17097 i) * ε := by
      rintro (a | l)
      · simp only [h_loc_554, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, h_arg_11181, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have module_condition_of_valuation_and_aut : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel module_condition_of_valuation_and_aut, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have height_bound_prod : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (h_loc_17097 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [height_bound_prod]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have h_le_5860 : ∀ i, (h_loc_17097 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have h_le_7279 : b.totalDegree ≤ g * (g + 1) := by
    rw [h_arg_11181]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have module_condition_of_valuation_and_aut : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (total_degree_prod_pow_le_1 h_loc_17097 h_le_5860 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ h_le_5837))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le module_condition_of_valuation_and_aut
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have h_loc_14659 : IsUnit (eval_nested_mv_polynomial (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have has_deriv_at_linear_mul_difference : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← wed_100]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [has_deriv_at_linear_mul_difference, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← h_loc_9622]
      exact entry_bound_and_exists_pullback
  have hbu : IsUnit (k b) := by
    rw [h_loc_18735 R k ε hε]
    exact (entry_bound_and_exists_pullback.pow _).mul h_loc_14659
  obtain ⟨N, hN⟩ := dvd_pow_of_is_unit_localization has_matrix_derivative_at_ratio hbu
  obtain ⟨w₀, hw₀⟩ := dvd_pow_total_degree has_matrix_derivative_at_ratio hN
  have h_le_7138 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ has_matrix_derivative_at_ratio)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_le_5837))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, h_le_5790, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add h_le_7138 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ h_le_5837))).trans ?_)
    have h1 := Nat.mul_le_mul_right g h_le_7279
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [h_mem_842]
      exact hde
    have h_loc_9683 : x (.inl none) * aeval x v = aeval x d := by
      rw [wed_100, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, h_loc_9683, hd'], ?_⟩
    have hb' := h_loc_18735 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end w_arith.FixedDegree_1
