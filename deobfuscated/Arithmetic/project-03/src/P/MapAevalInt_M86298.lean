import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem map_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem signed_binomial_succ (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mul_one_add_variable {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem witt_pow_coeff_zero_of_lt {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem augmented_witt_coordinate_formula (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    augmented_witt_coordinates (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) := rfl

theorem augmented_witt_coordinates_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    augmented_witt_coordinates (ι := ι) (φ := φ) (s := s) p K n aeval_sum_eq_zero_iff = 1 + augmented_witt_vector p K n := rfl

theorem augmented_witt_coordinates_apply (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    augmented_witt_coordinates (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aeval_weighted_homogenization {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : augmented_variable_index ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt aeval_sum_eq_zero_iff ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (weighted_degree w U) * aeval pt (hom (s := s) w (weighted_degree w U) U) := by
  classical
  have h1 : pt aeval_sum_eq_zero_iff * b 1 = 1 := by rw [mul_comm, ← pow_one (pt aeval_sum_eq_zero_iff), hb]
  have hu : IsUnit (pt aeval_sum_eq_zero_iff) := ⟨⟨pt aeval_sum_eq_zero_iff, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ weighted_degree w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt aeval_sum_eq_zero_iff ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt aeval_sum_eq_zero_iff ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (weighted_degree w U) * pt aeval_sum_eq_zero_iff ^ (weighted_degree w U - Finsupp.weight w a) * pt aeval_sum_eq_zero_iff ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (weighted_degree w U) * pt aeval_sum_eq_zero_iff ^ (weighted_degree w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem exists_integer_specialization_of_pos (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    exists_nonzero_integer_specialization (ι := ι) (φ := φ) (s := s) K n hn (X (adjoint_relation_of_comparison n hn)) = 1 := by
  rw [exists_nonzero_integer_specialization]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem specialization_var_of_ne (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : RelationTerm (fun _ : augmented_variable_index ι φ s => n))
    (wed_100 : v ≠ adjoint_relation_of_comparison n hn) : exists_nonzero_integer_specialization K n hn (X v) = X v := by
  rw [exists_nonzero_integer_specialization]
  refine (aeval_X _ _).trans ?_
  exact if_neg wed_100

theorem augmented_witt_vector_identity (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [augmented_witt_vector]

theorem truncate_augmented_witt_coordinate (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (transfer_of_algebraic_independent_images : ℕ) :
    WittVector.truncate n (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n transfer_of_algebraic_independent_images) *
      WittVector.truncate n (1 + augmented_witt_vector (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) ^ transfer_of_algebraic_independent_images = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1)) with h_loc_22791
  have hN : N ^ (m + 1) = 0 := by
    rw [h_loc_22791, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, witt_pow_coeff_zero_of_lt _ (augmented_witt_vector_identity p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ transfer_of_algebraic_independent_images, WittVector.truncate (m + 1) (augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) transfer_of_algebraic_independent_images) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((transfer_of_algebraic_independent_images + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro transfer_of_algebraic_independent_images
    simp only [augmented_witt_coordinate, map_sum, map_mul, map_intCast, map_pow, h_loc_22791]
  rw [map_add, map_one, ← h_loc_22791]
  induction transfer_of_algebraic_independent_images with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ transfer_of_algebraic_independent_images ih =>
    rw [hB] at ih ⊢
    have step := sum_mul_one_add_variable N m hN (fun i => (-1 : ℤ) ^ i * ((transfer_of_algebraic_independent_images + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((transfer_of_algebraic_independent_images + i - 1).choose i : ℤ)) (by simp) (fun i => signed_binomial_succ transfer_of_algebraic_independent_images i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ transfer_of_algebraic_independent_images), ← mul_assoc, step, ih]

end

theorem polynomial_matrix_condition_holds : augmented_witt_lift_coeff_eval := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have trace_bound_of_entry_bounds : ∀ x y : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply trace_bound_of_entry_bounds
    have h_loc_24996 : ∀ l : ι, WittVector.truncate n (WittVector.map (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
        (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)) =
        WittVector.truncate n (augmented_witt_coordinates (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl l)) *
          WittVector.truncate n (augmented_witt_coordinate (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l)) := by
      intro l
      rw [← map_mul, augmented_witt_coordinate_formula]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [exists_universal_support_polynomial, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, augmented_variable_hom, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).toRingHom
          (padic_polynomial_atlas_3 p n ρ i))
        = aeval (fun l => WittVector.truncate n (augmented_witt_coordinates (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl l)) *
            WittVector.truncate n (augmented_witt_coordinate (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l))) (ρ i) := by
          rw [show padic_polynomial_atlas_3 p n ρ i = aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i) from rfl,
            map_aeval_int, map_aeval_int]
          simp only [Function.comp_def, h_loc_24996]
      _ = WittVector.truncate n (augmented_witt_coordinate (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ augmented_witt_coordinates (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
              (hom (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i)) :=
          aeval_weighted_homogenization (exists_integral_lift_of_integer n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n)
            (fun transfer_of_algebraic_independent_images => WittVector.truncate n (augmented_witt_coordinate p (PrimeLocalAnalysis.padic_matrix_set_transform p) n transfer_of_algebraic_independent_images))
            (fun transfer_of_algebraic_independent_images => by
              simp only [Function.comp_apply, augmented_witt_coordinates_eq]
              exact truncate_augmented_witt_coordinate p n hn transfer_of_algebraic_independent_images)
      _ = _ := by rw [map_mul, map_aeval_int]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι φ s => n))).coeff m = 0 ∨
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (augmented_witt_vector_identity p _ n)
      · exact Or.inl (h1 m h)
    have is_unit_of_matrix_base_change : ∀ l : augmented_variable_index ι φ s, WittVector.map (exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom
        (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) = augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [augmented_witt_coordinate_formula]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact specialization_var_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => n) => v.1.1) h
            simp [aeval_sum_eq_zero_iff, adjoint_relation_of_comparison] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + augmented_witt_vector p (PrimeLocalAnalysis.padic_matrix_set_transform p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [exists_universal_support_polynomial, augmented_witt_vector, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact exists_integer_specialization_of_pos _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact specialization_var_of_ne _ n hn _ (fun h => by
              have := congrArg (fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => n) => v.1.2) h
              simp [adjoint_relation_of_comparison] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [augmented_witt_coordinates_apply]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact specialization_var_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => n) => v.1.1) h
            simp [aeval_sum_eq_zero_iff, adjoint_relation_of_comparison] at this)
        · rw [dif_neg hm, map_zero]
    have hr : augmented_witt_lift (s := s) p n k τ ρ u (Sum.inl i) = aeval (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (hom (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i)) := rfl
    have hc : exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ((aeval (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (hom (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn).toRingHom (aeval (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
          (hom (s := s) (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, map_aeval_int]
    simp only [Function.comp_def, is_unit_of_matrix_base_change]

end w_arith.E.finsupp_integer_weight_compatibility
