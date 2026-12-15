module
public import P.ProjectiveImageCriterion_M90199
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

namespace integral_growth_transfer

theorem bounded_of_lift {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero_1 (g : ℕ) {σ : Type} : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded_1]

theorem sum_eq_of_injective_support {M : Type} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n) (F : Fin m → M) :
    ∑ i : Fin n, (if h : (i : ℕ) < m then F ⟨i, h⟩ else 0) = ∑ i : Fin m, F i := by
  have h1 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) n
  have h2 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) m
  simp only [Fin.is_lt, dite_true, Fin.eta] at h2
  rw [h1, h2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Finset.sum_range_add]
  simp

variable {K ι : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem aeval_mem_of_integral_coeffs (S : Subring K) {w : ι → K} (hw : ∀ l, w l ∈ S) (P : MvPolynomial ι ℤ) : aeval w P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (hw l)

theorem generated_subring_le_generated_field (N : ℕ) (w : ι → K) : generated_subring_at_level N w ≤ (gen w).toSubring := by
  refine Subring.closure_le.mpr ?_
  rintro x (rfl | ⟨l, rfl⟩)
  · exact (gen w).inv_mem ((gen w).natCast_mem N)
  · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)

omit [CharZero K] in
theorem eval_map_int_coefficients {Λ : Type} [CommRing Λ] (ψ : Λ →+* K) (w : ι → K) (F : MvPolynomial ι ℤ) :
    eval₂Hom ψ w (map_int_coefficients Λ F) = aeval w F := by
  rw [eval₂Hom_map_hom, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

theorem exists_integer_polynomial_clear_denominators {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ]
    (P : MvPolynomial ι Λ) : ∃ (k : ℕ) (F : MvPolynomial ι ℤ), C ((n : Λ) ^ k) * P = map_int_coefficients Λ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj n c
    refine ⟨k, C a, ?_⟩
    simp only [eq_intCast] at h
    rw [← C_mul, mul_comm, h]
    simp [map_int_coefficients]
  | add p q hp hq =>
    obtain ⟨k₁, F₁, h₁⟩ := hp
    obtain ⟨k₂, F₂, h₂⟩ := hq
    refine ⟨k₁ + k₂, C (n ^ k₂) * F₁ + C (n ^ k₁) * F₂, ?_⟩
    have e₁ : map_int_coefficients Λ (C (n ^ k₂) * F₁) = C ((n : Λ) ^ k₂) * (C ((n : Λ) ^ k₁) * p) := by
      rw [h₁]; simp [map_int_coefficients]
    have e₂ : map_int_coefficients Λ (C (n ^ k₁) * F₂) = C ((n : Λ) ^ k₁) * (C ((n : Λ) ^ k₂) * q) := by
      rw [h₂]; simp [map_int_coefficients]
    rw [map_add, e₁, e₂, pow_add, C_mul]
    ring
  | mul_X p l hp =>
    obtain ⟨k, F, h⟩ := hp
    exact ⟨k, F * X l, by rw [map_mul, ← h, map_X, mul_assoc]⟩

omit [CharZero K] in
theorem localized_ideal_span_criterion {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ] (ψ : Λ →+* K)
    {w : ι → K} {κ : Type} {f : κ → MvPolynomial ι ℤ} {M : ℕ}
    (hgen : ∀ F ∈ witt_constraint_polynomials w, ∃ a : ℕ, M ^ a • F ∈ Ideal.span (Set.range f))
    (hM : IsUnit (M : Λ)) (hn : IsUnit (n : Λ)) (P : MvPolynomial ι Λ) (hP : eval₂Hom ψ w P = 0) :
    P ∈ ideal_of_integer_polynomials Λ f := by
  obtain ⟨k, F, hF⟩ := exists_integer_polynomial_clear_denominators n P
  have exists_det_difference_representation : F ∈ witt_constraint_polynomials w := by
    rw [RingHom.mem_ker]
    show aeval w F = 0
    rw [← eval_map_int_coefficients ψ w, ← hF, map_mul, hP, mul_zero]
  obtain ⟨a, ha⟩ := hgen F exists_det_difference_representation
  have hmem := Ideal.mem_map_of_mem (map_int_coefficients Λ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, ← hF, nsmul_eq_mul, ← mul_assoc] at hmem
  refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp hmem
  have hu : IsUnit (C ((M : Λ) ^ a * (n : Λ) ^ k) : MvPolynomial ι Λ) := ((hM.pow a).mul (hn.pow k)).map C
  simpa [C_mul, C_pow] using hu

variable (N : ℕ) (w : ι → K)

abbrev localization_away_hom (hN : N ≠ 0) : Localization.Away (N : ℤ) →+* K :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN)

theorem eval_localization_mem_generated_subring (hN : N ≠ 0) (P : MvPolynomial ι (Localization.Away (N : ℤ))) :
    eval₂Hom (localization_away_hom N hN) w P ∈ generated_subring_at_level N w := by
  have hinv : (N : K)⁻¹ ∈ generated_subring_at_level N w := Subring.subset_closure (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj (N : ℤ) c
    have h' := congrArg (localization_away_hom (K := K) N hN) h
    simp only [map_mul, map_pow, localization_away_hom, IsLocalization.Away.lift_eq] at h'
    have hN' : (N : K) ≠ 0 := by exact_mod_cast hN
    have hc : IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN) c =
        (a : K) * (N : K)⁻¹ ^ k := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN')]
      simpa using h'
    simp only [eval₂Hom_C, localization_away_hom, hc]
    exact (generated_subring_at_level N w).mul_mem (intCast_mem _ a) ((generated_subring_at_level N w).pow_mem hinv k)
  | add p q hp hq => simpa using (generated_subring_at_level N w).add_mem hp hq
  | mul_X p l hp =>
    simpa using (generated_subring_at_level N w).mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self l)))

theorem exists_eval_of_generated_sublattice (hN : N ≠ 0) {x : K} (hx : x ∈ generated_subring_at_level N w) :
    ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom (localization_away_hom N hN) w P = x := by
  suffices h : generated_subring_at_level N w ≤ (eval₂Hom (localization_away_hom N hN) w).range from h hx
  refine Subring.closure_le.mpr ?_
  rintro y (rfl | ⟨l, rfl⟩)
  · refine ⟨C (IsLocalization.Away.invSelf (N : ℤ)), ?_⟩
    have h1 := congrArg (localization_away_hom (K := K) N hN) (IsLocalization.Away.mul_invSelf (S := Localization.Away (N : ℤ)) (N : ℤ))
    simp only [map_mul, map_one, localization_away_hom, IsLocalization.Away.lift_eq] at h1
    rw [eval₂Hom_C]
    exact eq_inv_of_mul_eq_one_right (by simpa using h1)
  · exact ⟨X l, eval₂Hom_X' _ _ _⟩

end integral_growth_transfer

open integral_growth_transfer in
theorem integral_growth_transfer_holds : integral_growth_transfer := by
  intro G G' hL h_loc_3778 lattice_period_condition_holds h_arg_7521 E g ι κ μ _ _ _ w v hw wed_100 hκ
  obtain ⟨f, hf, hgen⟩ := lattice_period_condition_holds E g ι w hw
  obtain ⟨m, A, hA, h_arg_865⟩ := h_arg_7521 E g ι κ μ w v hw wed_100 hκ
  obtain ⟨m', B, hB, hAB, h_arg_2671⟩ :=
    h_loc_3778.2.2.2.2.2.1 (G g) ι (Fin m) κ (Fin (G g)) A f hA (by simp) (fun j => (hf j).2)
  have continuous_matrix_eq : G g ≤ G' g := Lift.le hL (i := 1) le_rfl (by norm_num)
  have differential_eq : G (G g) ≤ G' g := Lift.le hL (i := 2) le_rfl (by norm_num)
  have hm' : m' ≤ G' g := by
    have := hB.1
    simp only [card_fin] at this
    omega
  have hrel : Ideal.span (Set.range f) ≤ witt_constraint_polynomials w :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  have h_loc_2355 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ gen w := fun P =>
    aeval_mem_of_integral_coeffs (gen w).toSubring (fun l => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)) P
  let b : Fin (G' g) → κ → MvPolynomial ι ℤ := fun i j => if h : (i : ℕ) < m' then B j ⟨i, h⟩ else 0
  refine ⟨b, fun i j => ?_, fun i s => ?_, ?_⟩
  · by_cases h : (i : ℕ) < m'
    · simpa [b, h] using bounded_of_lift differential_eq (hB.2 j ⟨i, h⟩)
    · simpa [b, h] using bounded_zero_1 (G' g)
  · by_cases h : (i : ℕ) < m'
    · simp only [b, h, dite_true]
      refine (h_arg_865 (fun j => aeval w (B j ⟨i, h⟩)) (fun j => h_loc_2355 _)).mpr (fun r => ?_) s
      have hr := hrel (hAB r ⟨i, h⟩)
      rw [RingHom.mem_ker, Matrix.mul_apply] at hr
      simpa using hr
    · simp [b, h]
  · intro N hN hdvd a ha
    set ψ := localization_away_hom (K := E.K) N hN
    have h_le_634 : IsUnit (N : (Localization.Away (N : ℤ))) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ)
    have hunit : ∀ t : ℕ, t ∣ N → IsUnit (t : (Localization.Away (N : ℤ))) := fun t ht => by
      obtain ⟨u, rfl⟩ := ht
      exact isUnit_of_mul_isUnit_left (by simpa using h_le_634)
    have h_loc_10219 : IsUnit ((N : ℤ) : (Localization.Away (N : ℤ))) := by simpa using h_le_634
    have hlift : ∀ j, ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom ψ w P = a j := fun j =>
      exists_eval_of_generated_sublattice N w hN (a j).2
    choose x hx using hlift
    have house_zero_2 := (h_arg_865 (fun j => (a j : E.K)) (fun j => generated_subring_le_generated_field N w (a j).2)).mp ha
    have h_loc_23743 : ∀ r, (A.map (map_int_coefficients (Localization.Away (N : ℤ))) *ᵥ x) r ∈ ideal_of_integer_polynomials (Localization.Away (N : ℤ)) f := fun r => by
      refine localized_ideal_span_criterion (Λ := Localization.Away (N : ℤ)) (N : ℤ) ψ hgen
        (hunit _ ((Nat.factorial_dvd_factorial continuous_matrix_eq).trans hdvd)) h_loc_10219 _ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      simp only [eval_map_int_coefficients, hx]
      exact house_zero_2 r
    obtain ⟨z, hz⟩ := h_arg_2671 (Localization.Away (N : ℤ)) (hunit _ ((Nat.factorial_dvd_factorial differential_eq).trans hdvd)) x h_loc_23743
    refine ⟨fun i => if h : (i : ℕ) < m' then ⟨eval₂Hom ψ w (z ⟨i, h⟩), eval_localization_mem_generated_subring N w hN _⟩ else 0,
      fun j => ?_⟩
    have hj := congrArg (eval₂Hom ψ w) (congrFun hz j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at hj
    simp only [eval_map_int_coefficients, hx] at hj
    rw [← hj, ← sum_eq_of_injective_support hm']
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < m'
    · simp [b, h, mul_comm]
    · simp [b, h]

end w_arith.number_field_absolute_value_condition_33
