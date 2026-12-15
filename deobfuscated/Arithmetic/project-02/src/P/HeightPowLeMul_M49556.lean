module
public import P.ModelLiftingPrinciples_M00923
public import P.BombieriLangHeightConjectureHolds_M88644

public section
noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1.ArithmeticPolynomials_6
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V.EffectiveForm_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

theorem height_pow_le_mul (hH : w_arith.V.is_adapted_family.integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, derivation_finset_prod, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := height_pow_le_mul hH x n
    push_cast
    linarith

theorem witt_int_cast_unit_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p _).not.mpr hp

theorem witt_vector_prime_reduction {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := witt_int_cast_unit_of_not_dvd hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem witt_coeff_zero_ne_of_unit {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem aev_103 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem eval_witt_variable_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : WittCoordinateLift p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (disjoint_average_norm_dist_bounds p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [disjoint_average_norm_dist_bounds, ev, exists_universal_support_polynomial, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem aeval_witt_rational_substitution {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (symplectic_comparison_of_auxiliary_bounds M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * symplectic_comparison_of_auxiliary_bounds) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![symplectic_comparison_of_auxiliary_bounds, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (witt_rational_substitution ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [witt_rational_substitution, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [witt_rational_substitution, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [witt_rational_substitution]

theorem bounded_witt_rational_substitution {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, Bounded_1 c (ρ i)) (hE : Bounded_1 g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    Bounded_1 (c + g + a + e + 2) (witt_rational_substitution ρ E u a e q) := by
  have L := bombieri_lang_height_conjecture_holds_1 (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, Bounded_1 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → Bounded_1 b P → Bounded_1 b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded_1 b P → Bounded_1 b Q →
      Bounded_1 (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded_1 b P → Bounded_1 b' Q →
      Bounded_1 (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have h_loc_25116 : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, Bounded_1 b P →
      Bounded_1 b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (bombieri_lang_height_conjecture_holds_1 ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have ten_101 : ∀ (v : ι ⊕ Fin 3) (n : ℕ), Bounded_1 n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (h_loc_25116 (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (h_loc_25116 hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (ten_101 (.inl u) a) (ten_101 (.inr 1) e))))

theorem exists_nonzero_norm_witness (hH : w_arith.V.is_adapted_family.integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : lie_hom_of_commutator y ≤ L) :
    ∃ symplectic_comparison_of_auxiliary_bounds : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * symplectic_comparison_of_auxiliary_bounds ∧ Algebra.norm ℤ y ≠ 0 ∧
      lie_hom_of_commutator ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = derivation_finset_prod (Algebra.norm ℤ y) ∧
      derivation_finset_prod (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ lie_hom_of_commutator symplectic_comparison_of_auxiliary_bounds ≤ 2 * finrank ℚ F * L := by
  obtain ⟨symplectic_comparison_of_auxiliary_bounds, h_le_5623⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : lie_hom_of_commutator ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = derivation_finset_prod (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ lie_hom_of_commutator y := ((hH F).2 y y).2.2.2.1
  have hN : derivation_finset_prod (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have h_loc_486 := ((hH F).2 symplectic_comparison_of_auxiliary_bounds y).2.2.2.2.1 hy
  rw [mul_comm, ← h_le_5623, hlh] at h_loc_486
  refine ⟨symplectic_comparison_of_auxiliary_bounds, h_le_5623, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end w_arith.scalar_extension_condition_1.EffectiveForm_1.ArithmeticPolynomials_6
