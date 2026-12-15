module
public import P.PolynomialDegreeCondition_M07693

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev prime_local_ring (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def other_variables_to_local_ring (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* prime_local_ring y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (prime_local_ring y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma variable_separation_injective (y : ι) :
    Function.Injective (other_variables_to_local_ring (K := K) y) := by
  unfold other_variables_to_local_ring
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (prime_local_ring y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def constants_to_local_ring (y : ι) : K →+* prime_local_ring y K :=
  (other_variables_to_local_ring y).comp C

private def local_polynomial_hom (y : ι) : MvPolynomial ι K →+* Polynomial (prime_local_ring y K) :=
  (Polynomial.mapRingHom (other_variables_to_local_ring y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma univariate_specialization_injective (y : ι) : Function.Injective (local_polynomial_hom (K := K) y) :=
  (Polynomial.map_injective _ (variable_separation_injective y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma nat_degree_le_degree_of (y : ι) (p : MvPolynomial ι K) :
    (local_polynomial_hom y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma specialize_variable_self (y : ι) :
    local_polynomial_hom y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [local_polynomial_hom, optionEquivLeft_X_none]

private lemma specialize_other_variable {y v : ι} (h : v ≠ y) :
    local_polynomial_hom y (X v : MvPolynomial ι K) = Polynomial.C (other_variables_to_local_ring y (X ⟨v, h⟩)) := by
  simp [local_polynomial_hom, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma specialize_constant_1 (y : ι) (a : K) :
    local_polynomial_hom y (C a : MvPolynomial ι K) = Polynomial.C (constants_to_local_ring y a) := by
  simp [local_polynomial_hom, constants_to_local_ring, optionEquivLeft_C]

private def augmented_substitution (y : ι) (ρ : prime_local_ring y K) (v : ι) : prime_local_ring y K :=
  if h : v = y then ρ else other_variables_to_local_ring y (X ⟨v, h⟩)

private lemma eval_specialize (y : ι) (ρ : prime_local_ring y K) (p : MvPolynomial ι K) :
    (local_polynomial_hom y p).eval ρ = eval₂Hom (constants_to_local_ring y) (augmented_substitution y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (local_polynomial_hom y) =
      eval₂Hom (constants_to_local_ring y) (augmented_substitution y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [specialize_constant_1]
    · intro v
      by_cases h : v = y
      · subst h
        simp [specialize_variable_self, augmented_substitution]
      · simp [specialize_other_variable h, augmented_substitution, h]
  exact RingHom.congr_fun key p

private lemma derivative_separate_variable (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (local_polynomial_hom y p) = local_polynomial_hom y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize_constant_1]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [specialize_variable_self]
      ring
    · simp [specialize_other_variable h, Ne.symm h]
      ring

private lemma eval_specialize_ne_zero (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : prime_local_ring y K) : (local_polynomial_hom y p).eval ρ ≠ 0 := by
  have h0 : (local_polynomial_hom y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((nat_degree_le_degree_of y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (local_polynomial_hom (K := K) y)] at hc
  exact hp (univariate_specialization_injective y hc)

omit [DecidableEq ι] in
private lemma eval_congr_on_vars {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma aeval_int_eq_smul_of_map_eq {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma eval_map_integer_coefficients (y : ι) (x : ι → prime_local_ring y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (constants_to_local_ring y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (prime_local_ring y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma degree_of_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem polynomial_degree_condition_holds_6 : eq_zero_of_low_degree_vanishing_on_system := by
  intro ι _ V P K _ r hrv hrd hΔ h_mem_816
  classical
  have is_unit_of_matrix_base_change : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have hme_109 : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.tower_1 ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.mem_of_tower_constants
  have hG := P.polynomial_identity_2
  set G := V.eqn ⟨P.tower_1, P.mem_of_tower_constants⟩ with h_loc_7129
  set g := local_polynomial_hom P.tower_1 (map (Int.castRingHom K) G) with h_arg_11927
  have hlead := eval_specialize_ne_zero P.tower_1 (hme_109 _ P.polynomial_identity)
    (is_unit_of_matrix_base_change _ P.map_dvd_left)
  have h_loc_4303 : (local_polynomial_hom P.tower_1 (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((nat_degree_le_degree_of _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hme_109 _ P.polynomial_identity (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero h_loc_4303
  have hc0 : (local_polynomial_hom P.tower_1 (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have h_le_1675 : g.natDegree = P.degree := by
    rw [h_arg_11927, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      specialize_variable_self, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (nat_degree_le_degree_of _ _).trans_lt
        ((degree_of_map_le _ _ _).trans_lt P.coefficient_identity_2)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_le_1675
    exact P.degree_pos.ne h_le_1675
  have h_loc_14836 : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (local_polynomial_hom P.tower_1 (map (Int.castRingHom K) q)).eval ρ)
      P.exists_integer_of_power_basis_exists_root
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← derivative_separate_variable, ← h_arg_11927] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact eval_specialize_ne_zero P.tower_1 (hme_109 _ P.polynomial_map_condition)
      (is_unit_of_matrix_base_change _ P.map_dvd_map_1) ρ hb.symm
  have h_loc_15752 : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact h_loc_14836 t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup h_loc_15752, IsAlgClosed.card_roots_eq_natDegree, h_le_1675]
  have h_mem_2153 : ∀ ρ ∈ g.roots.toFinset, (local_polynomial_hom P.tower_1 r).eval ρ = 0 := by
    intro ρ hρ
    have scaled_root_bound : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := augmented_substitution P.tower_1 ρ with exists_ad_nilpotent_eigenvector_of_row_pairings
    set ev := eval₂Hom (Int.castRingHom (prime_local_ring P.tower_1 K)) with exi_115
    let x : ι → prime_local_ring P.tower_1 K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.tower_1 then ev pt (P.exists_cleared_numerator v) / ev pt P.denominator
      else pt v
    have h_loc_19329 : ∀ v, (v ∉ V.dependent ∨ v = P.tower_1) → x v = pt v := by
      intro v wed_100
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [exi_115, ← eval_map_integer_coefficients, ← eval_specialize]
      exact eval_specialize_ne_zero P.tower_1 (hme_109 _ P.coefficient_identity)
        (is_unit_of_matrix_base_change _ P.map_dvd_right) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (prime_local_ring P.tower_1 K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases h_lt_331 : i = P.tower_1
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.tower_1, P.mem_of_tower_constants⟩ := Subtype.ext h_lt_331
        rw [hsub, eval_congr_on_vars _ (g₂ := pt)
          (fun v wed_100 => h_loc_19329 v (P.evaluation_identity v wed_100)), ← h_loc_7129, ← eval_map_integer_coefficients,
          ← eval_specialize, ← h_arg_11927]
        exact scaled_root_bound
      · rw [P.polynomial_identity_7 ⟨i, hi⟩ h_lt_331, map_sub, map_mul, eval₂Hom_X',
          eval_congr_on_vars _ (g₂ := pt)
            (fun v wed_100 => h_loc_19329 v (Or.inl (P.coefficient_identity v wed_100))),
          eval_congr_on_vars _ (g₂ := pt) (p := P.exists_cleared_numerator i)
            (fun v wed_100 => h_loc_19329 v (P.substitution_identity_1 i hi h_lt_331 v wed_100))]
        simp only [x, ite_eq_left (And.intro hi h_lt_331)]
        rw [← exi_115, mul_div_cancel₀ _ hden, sub_self]
    have hr := @h_mem_816 (prime_local_ring P.tower_1 K) _ (constants_to_local_ring P.tower_1).toAlgebra x
      (fun i => by rw [aeval_int_eq_smul_of_map_eq]; exact heq i)
    rw [eval_specialize, ← eval_congr_on_vars _ (fun v wed_100 => h_loc_19329 v (hrv v wed_100))]
    exact hr
  have house_zero_2 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (local_polynomial_hom P.tower_1 r)
    g.roots.toFinset h_mem_2153 (by rw [hcard]; exact (nat_degree_le_degree_of _ r).trans_lt hrd)
  exact univariate_specialization_injective P.tower_1 (house_zero_2.trans (map_zero _).symm)

end w_arith.AbelianHeights_1
