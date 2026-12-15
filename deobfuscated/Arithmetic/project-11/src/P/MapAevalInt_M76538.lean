import P.AtlasEndomorphism_M69338

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem map_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem alternating_choose_succ (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem sum_mul_one_add_variable {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem witt_pow_coeff_zero_of_lt {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem atlas_polynomial_identity (K : Type) [CommRing K] :
    (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [tower_witt_vector]

private theorem truncate_witt_iteration (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n m) *
      WittVector.truncate n (1 + tower_witt_vector (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (tower_witt_vector (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (d + 1)) with hN
  have lie_103 : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, witt_pow_coeff_zero_of_lt _ (atlas_polynomial_identity _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [tower_witt_polynomial, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := sum_mul_one_add_variable N d lie_103
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (alternating_choose_succ m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem aeval_scaled_homogeneous_extension {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : tower_index ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x distinguished_tower_index ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (weighted_degree_2 w U) * aeval x (exists_homogeneous_extension (s := s) w (weighted_degree_2 w U) U) := by
  classical
  have h1 : x distinguished_tower_index * b 1 = 1 := by rw [mul_comm, ← pow_one (x distinguished_tower_index), hb]
  have hu : IsUnit (x distinguished_tower_index) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [exists_homogeneous_extension, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ weighted_degree_2 w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x distinguished_tower_index ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (weighted_degree_2 w U) * x distinguished_tower_index ^ (weighted_degree_2 w U - Finsupp.weight w a) *
      x distinguished_tower_index ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (weighted_degree_2 w U) * x distinguished_tower_index ^ (weighted_degree_2 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem atlas_endomorphism_identity (K : Type) [Field K] (hn : 0 < n) :
    atlas_endomorphism (ι := ι) (φ := φ) (s := s) K n hn (X (uniform_relation_term n hn)) = 1 := by
  rw [atlas_endomorphism, aeval_X, ite_eq_left rfl]

private theorem atlas_endomorphism_fixes_other_variable (K : Type) [Field K] (hn : 0 < n)
    {v : RelationTerm (fun _ : tower_index ι φ s => n)} (wed_100 : v ≠ uniform_relation_term n hn) :
    atlas_endomorphism K n hn (X v) = X v := by
  rw [atlas_endomorphism, aeval_X, ite_eq_right wed_100]

private theorem atlas_coordinate_eq (hn : 0 < n) (l : tower_index ι φ s) :
    WittVector.map (atlas_endomorphism (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom
      (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) =
        tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n l := by
  have eva_108 : ∀ {l : tower_index ι φ s} {m : ℕ} (h : m < n), l ≠ distinguished_tower_index ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : RelationTerm (fun _ : tower_index ι φ s => n)) ≠ uniform_relation_term n hn := by
    rintro l m h hl he
    simp only [uniform_relation_term, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ distinguished_tower_index → WittVector.map (atlas_endomorphism (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom
      (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) =
        exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact atlas_endomorphism_fixes_other_variable _ hn (eva_108 hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : tower_index ι φ s => n))).coeff m = 0 ∨
        (tower_witt_vector (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (atlas_polynomial_identity _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inr (Sum.inl ())) =
      1 + tower_witt_vector p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [exists_universal_support_polynomial, tower_witt_vector, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact atlas_endomorphism_identity _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact atlas_endomorphism_fixes_other_variable _ hn (eva_108 hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [distinguished_tower_index])

theorem specialize_witt_coordinate (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
        (indexed_padic_subspace p n ρ i)).coeff j =
      (tower_witt_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i)) *
        aeval (tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
          (exists_homogeneous_extension (s := s) (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
        (indexed_padic_subspace p n ρ i)) =
      WittVector.truncate n
        (tower_witt_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i)) *
          aeval (tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
            (exists_homogeneous_extension (s := s) (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
        (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)) =
      WittVector.truncate n (tower_witt_coordinate_lift (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl l)) *
        WittVector.truncate n (tower_witt_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (weighted_coordinate_degree n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [exists_universal_support_polynomial, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specialize_option_vars, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (tower_witt_coordinate_lift (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl l)) *
          WittVector.truncate n (tower_witt_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (weighted_coordinate_degree n k τ l)))
          (ρ i) := by
        rw [indexed_padic_subspace, map_aeval_int, map_aeval_int]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (aeval_scaled_homogeneous_extension (weighted_coordinate_degree n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
          (fun m => WittVector.truncate n (tower_witt_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) n m))
          (fun m => truncate_witt_iteration hn m)).trans ?_
        rw [map_mul, map_aeval_int]

theorem truncated_coordinate_formula (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    atlas_endomorphism (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ((tower_witt_lift (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
        (exists_homogeneous_extension (s := s) (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [tower_witt_lift, weighted_coordinate_polynomial]
  refine (WittVector.map_coeff (atlas_endomorphism (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (atlas_endomorphism (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom) ∘
      exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) = tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) n :=
    funext (atlas_coordinate_eq hn)
  rw [map_aeval_int, h]

end ExplicitBounds_1.polynomial_lifting_property
