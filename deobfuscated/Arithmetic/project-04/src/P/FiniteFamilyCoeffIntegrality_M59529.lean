import Mathlib
import P.NotDvdFactorsOfNotDvdMul_M75639

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425
noncomputable section

def valuation_ideal_model (V : ValuationSubring base_field) {σ : Type} (I : Ideal (MvPolynomial σ base_field)) : Ideal (MvPolynomial σ (weierstrass_rational_function_3 V)) :=
  Ideal.span (reduce_polynomial V '' {P | P ∈ I ∧ ∀ m, P.coeff m ∈ V})

structure HomogeneousPolynomialSystem {k : Type} [Field k] (n M d : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) : Prop where
  induced_element_map : ∀ i, (F (Sum.inl i)).IsHomogeneous d
  is_algebraic_of_forall_valuation_subrings : ∀ j : Fin M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin n) k), (∀ l, (a l).IsHomogeneous l) ∧
    (X (Sum.inr j : Fin n ⊕ Fin M) : MvPolynomial (Fin n ⊕ Fin M) k) ^ e +
      ∑ l ∈ Finset.range e, rename (Sum.inl : Fin n → Fin n ⊕ Fin M) (a (e - l)) * X (Sum.inr j : Fin n ⊕ Fin M) ^ l ∈ I
  null : ∃ N : ℕ, d ≤ N ∧ ∀ i : Fin n, ∃ c : Fin n → MvPolynomial (Fin n ⊕ Fin M) k,
    (∀ j, (c j).IsHomogeneous (N - d)) ∧
    (X (Sum.inl i : Fin n ⊕ Fin M) : MvPolynomial (Fin n ⊕ Fin M) k) ^ N - ∑ j, c j * F (Sum.inl j) ∈ I

theorem mem_valuation_subring_of_integral_1 (V : ValuationSubring base_field) {x : base_field} (hx : IsIntegral ℤ x) :
    x ∈ V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
  rw [← hy]
  exact y.2

theorem is_unit_of_prime_not_dvd_1 {p : ℕ} (hp : p.Prime) (V : ValuationSubring base_field)
    (hV : V.valuation (p : base_field) < 1) {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n : V) := by
  have hcop : IsCoprime (p : V) (n : V) := by
    have h := (Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_or_dvd_of_prime hp n).resolve_right hn)).map (Int.castRingHom V)
    simpa using h
  by_contra hu
  obtain ⟨a, b, hab⟩ := hcop
  have projection_intertwines_matrix : (p : V) ∈ IsLocalRing.maximalIdeal V :=
    (V.valuation_lt_one_iff _).mpr (by simpa using hV)
  have hnm : (n : V) ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr hu
  have h1 : (1 : V) ∈ IsLocalRing.maximalIdeal V := by
    rw [← hab]
    exact add_mem (Ideal.mul_mem_left _ _ projection_intertwines_matrix) (Ideal.mul_mem_left _ _ hnm)
  exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one

theorem mem_of_integral_coprime_multiple {p m : ℕ} (hp : p.Prime) (V : ValuationSubring base_field)
    (hV : V.valuation (p : base_field) < 1) (hm : ¬ p ∣ m) {x : base_field} (hx : IsIntegral ℤ ((m : ℤ) • x)) :
    x ∈ V := by
  obtain ⟨u, hu⟩ := is_unit_of_prime_not_dvd_1 hp V hV hm
  have hinv : ((↑u⁻¹ : V) : base_field) * (m : base_field) = 1 := by
    have h := congrArg (fun z : V => (z : base_field)) u.inv_mul
    rw [hu] at h
    simpa using h
  have hx' : x = ((↑u⁻¹ : V) : base_field) * ((m : ℤ) • x) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, hinv, one_mul]
  rw [hx']
  exact V.mul_mem _ _ (↑u⁻¹ : V).2 (mem_valuation_subring_of_integral_1 V hx)

theorem finite_family_coeff_integrality {σ ι : Type} [Finite ι] (F : ι → MvPolynomial σ base_field) : ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
    ∀ V : ValuationSubring base_field, V.valuation (p : base_field) < 1 → ∀ i m', (F i).coeff m' ∈ V := by
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic ℤ base_field :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).mpr inferInstance
  obtain ⟨y, hy0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Finset.univ.biUnion fun i => (F i).support.image (F i).coeff)
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, fun p hp projection_intertwines_matrix V hV i m' => ?_⟩
  by_cases hm : m' ∈ (F i).support
  · apply mem_of_integral_coprime_multiple hp V hV projection_intertwines_matrix
    have hint := hy _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    rcases Int.natAbs_eq y with h | h
    · rw [← h]
      exact hint
    · have h' : (y.natAbs : ℤ) = -y := by omega
      rw [h', neg_smul]
      exact hint.neg
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact V.zero_mem

theorem coeff_reduce_polynomial_5 {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (e : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff e = valuation_submodule_element V (P.coeff e) := by
  classical
  rw [reduce_polynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h]
    simp only [valuation_submodule_element, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_polynomial_map_subtype {σ : Type} (V : ValuationSubring base_field) (Q : MvPolynomial σ V) :
    reduce_polynomial V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  ext e
  rw [coeff_reduce_polynomial_5, coeff_map, coeff_map]
  have h : V.subtype (Q.coeff e) ∈ V := (Q.coeff e).2
  simp only [valuation_submodule_element, h, ↓reduceDIte]
  rfl

theorem exists_valuation_subring_lift_1 {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field)
    (hP : ∀ e, P.coeff e ∈ V) : ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  classical
  refine ⟨∑ e ∈ P.support, monomial e ⟨P.coeff e, hP e⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (support_sum_monomial_coeff P)

theorem special_fiber_le_map_comap {σ : Type} (V : ValuationSubring base_field) (I : Ideal (MvPolynomial σ base_field)) :
    valuation_ideal_model V I ≤ (I.comap (map V.subtype)).map (map (IsLocalRing.residue V)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨P, ⟨h_mem_2304, hPc⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := exists_valuation_subring_lift_1 V P hPc
  rw [reduce_polynomial_map_subtype]
  exact Ideal.mem_map_of_mem _ h_mem_2304

theorem quotient_integrality_criterion (V : ValuationSubring base_field) {n M : ℕ} (J : Ideal (MvPolynomial (Fin n ⊕ Fin M) V))
    (hind : ∀ a : MvPolynomial (Fin n) V, rename Sum.inl a ∈ J → a = 0)
    (hint : ((Ideal.Quotient.mk J).comp
      (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom).IsIntegral)
    (P : MvPolynomial (Fin n) (weierstrass_rational_function_3 V))
    (hP : rename Sum.inl P ∈ J.map (map (IsLocalRing.residue V))) : P = 0 := by
  set f := (Ideal.Quotient.mk J).comp
    (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom with hf
  let _ : Algebra (MvPolynomial (Fin n) V) (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J) := f.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) V) (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J) := ⟨hint⟩
  obtain ⟨WittCoordinateLift, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective P
  set 𝔭 := RingHom.ker (map (IsLocalRing.residue V) : MvPolynomial (Fin n) V →+* MvPolynomial (Fin n) (weierstrass_rational_function_3 V))
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hbot : (⊥ : Ideal (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J)).under (MvPolynomial (Fin n) V) ≤ 𝔭 := by
    intro a ha
    have h0 : f a = 0 := ha
    have : a = 0 := hind a (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    simp [this]
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 ⊥ hbot
  have hQ' : ∀ a, a ∈ 𝔭 ↔ f a ∈ Q := fun a => by
    rw [← hQP]
    rfl
  rw [← map_rename, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _
    (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective), ← RingHom.ker_eq_comap_bot,
    Submodule.mem_sup] at hP
  obtain ⟨a, ha, b, hb, hab⟩ := hP
  rw [ker_map] at hb
  have h_loc_24222 : Ideal.Quotient.mk J b ∈ Q := by
    have hle : Ideal.map (C : V →+* MvPolynomial (Fin n ⊕ Fin M) V) (RingHom.ker (IsLocalRing.residue V)) ≤
        Q.comap (Ideal.Quotient.mk J) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hC : f (C r) ∈ Q := (hQ' (C r)).1 (by simpa [𝔭, RingHom.mem_ker] using hr)
      simpa [hf] using hC
    exact hle hb
  have h_loc_11712 : f WittCoordinateLift ∈ Q := by
    have : f WittCoordinateLift = Ideal.Quotient.mk J b := by
      rw [hf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hab, map_add,
        Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
    rw [this]
    exact h_loc_24222
  exact (hQ' WittCoordinateLift).2 h_loc_11712

theorem polynomial_integral_model_criterion (V : ValuationSubring base_field) {n M : ℕ} (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) base_field))
    (hind : ∀ P : MvPolynomial (Fin n) base_field, rename Sum.inl P ∈ I → P = 0)
    (χ : Fin M → Polynomial (MvPolynomial (Fin n) base_field)) (h_monic_17 : ∀ j, (χ j).Monic)
    (hχ : ∀ j, (χ j).eval₂ (rename Sum.inl : _ →ₐ[base_field] MvPolynomial (Fin n ⊕ Fin M) base_field).toRingHom
      (X (Sum.inr j)) ∈ I)
    (hc : ∀ j i e, ((χ j).coeff i).coeff e ∈ V)
    (P : MvPolynomial (Fin n) (weierstrass_rational_function_3 V)) (hP : rename Sum.inl P ∈ valuation_ideal_model V I) : P = 0 := by
  set J : Ideal (MvPolynomial (Fin n ⊕ Fin M) V) := I.comap (map V.subtype)
  have hcomm : (map V.subtype : MvPolynomial (Fin n ⊕ Fin M) V →+* _).comp
      (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom =
      (rename Sum.inl : MvPolynomial (Fin n) base_field →ₐ[base_field] MvPolynomial (Fin n ⊕ Fin M) base_field).toRingHom.comp
        (map V.subtype) := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  have hlift : ∀ j, ∃ ψ : Polynomial (MvPolynomial (Fin n) V), ψ.Monic ∧
      ψ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom
        (X (Sum.inr j)) ∈ J := by
    intro j
    have hl : χ j ∈ Polynomial.lifts (map V.subtype : MvPolynomial (Fin n) V →+* _) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      obtain ⟨Q, hQ⟩ := exists_valuation_subring_lift_1 V ((χ j).coeff i) (hc j i)
      exact ⟨Q, hQ⟩
    obtain ⟨ψ, hψ, -, h_measurable_40⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (h_monic_17 j)
    refine ⟨ψ, h_measurable_40, ?_⟩
    change _ ∈ I
    rw [Polynomial.hom_eval₂, hcomm, ← Polynomial.eval₂_map, hψ, map_X]
    exact hχ j
  choose ψ h_measurable_40 hψ using hlift
  refine quotient_integrality_criterion V J ?_ ?_ P (special_fiber_le_map_comap V I hP)
  · intro a ha
    have h1 : rename Sum.inl (map V.subtype a) ∈ I := by
      have : map V.subtype (rename Sum.inl a) ∈ I := ha
      rwa [map_rename] at this
    have h2 := hind _ h1
    exact map_injective _ (Subtype.val_injective) (by simpa using h2)
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction z using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk J (C a) = ((Ideal.Quotient.mk J).comp
          (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom) (C a) := by
        simp
      rw [this]
      exact RingHom.isIntegralElem_map _
    | add p q hp hq =>
      rw [map_add]
      exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine RingHom.IsIntegralElem.mul _ hp ?_
      rcases v with i | j
      · have : Ideal.Quotient.mk J (X (Sum.inl i)) = ((Ideal.Quotient.mk J).comp
            (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom) (X i) := by
          simp
        rw [this]
        exact RingHom.isIntegralElem_map _
      · refine ⟨ψ j, h_measurable_40 j, ?_⟩
        rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
        exact hψ j

theorem exists_monic_coordinate_relation (n M : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) base_field))
    (hind : ∀ P : MvPolynomial (Fin n) base_field, rename Sum.inl P ∈ I → P = 0)
    (hint : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) base_field), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : _ →ₐ[base_field] MvPolynomial (Fin n ⊕ Fin M) base_field).toRingHom (X (Sum.inr j)) ∈ I) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring base_field, V.valuation (p : base_field) < 1 →
      ∀ P : MvPolynomial (Fin n) (weierstrass_rational_function_3 V), rename Sum.inl P ∈ valuation_ideal_model V I → P = 0 := by
  choose χ h_monic_17 hχ using hint
  obtain ⟨m, hm, h_loc_16179⟩ := finite_family_coeff_integrality (ι := Σ j : Fin M, Fin ((χ j).natDegree + 1)) (σ := Fin n)
    (fun k => (χ k.1).coeff k.2)
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV P hP => polynomial_integral_model_criterion V I hind χ h_monic_17 hχ ?_ P hP⟩
  intro j i e
  by_cases hi : i ≤ (χ j).natDegree
  · exact h_loc_16179 p hp projection_intertwines_matrix V hV ⟨j, ⟨i, Nat.lt_succ_of_le hi⟩⟩ e
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp

theorem reduce_lift_eq_residue_map {ι : Type} (V : ValuationSubring base_field) (Q : MvPolynomial ι V) :
    reduce_polynomial V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have hR : ∀ a : V, valuation_submodule_element V (V.subtype a) = IsLocalRing.residue V a := fun a => by
    unfold valuation_submodule_element
    split_ifs with h
    · rfl
    · exact absurd a.2 h
  rw [coeff_map, reduce_polynomial, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, coeff_map, hR]
    simp
  · intro b _ hb
    rw [coeff_monomial]
    simp [hb]
  · intro hm
    rw [mem_support_iff, not_not, coeff_map] at hm
    have h0 : Q.coeff m = 0 := V.subtype_injective (by rw [hm, map_zero])
    rw [coeff_monomial, coeff_map, hR, h0, map_zero]
    simp

theorem exists_monic_integral_lift {σ : Type} (V : ValuationSubring base_field)
    (χ : Polynomial (MvPolynomial σ base_field)) (hχ : χ.Monic) (hc : ∀ k m, (χ.coeff k).coeff m ∈ V) :
    ∃ χ' : Polynomial (MvPolynomial σ V), χ'.map (map V.subtype) = χ ∧ χ'.Monic := by
  have hl : χ ∈ Polynomial.lifts (map V.subtype : MvPolynomial σ V →+* MvPolynomial σ base_field) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hc k m⟩, rfl⟩
  obtain ⟨q, hq, -, h_monic_17⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hχ
  exact ⟨q, hq, h_monic_17⟩

theorem map_eval_rename {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ τ : Type}
    (e : σ → τ) (χ : Polynomial (MvPolynomial σ R)) (x : MvPolynomial τ R) :
    map f (χ.eval₂ (rename e : MvPolynomial σ R →ₐ[R] MvPolynomial τ R).toRingHom x) =
      (χ.map (map f)).eval₂ (rename e : MvPolynomial σ S →ₐ[S] MvPolynomial τ S).toRingHom (map f x) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  apply ringHom_ext
  · intro r
    simp
  · intro i
    simp

theorem polynomial_relation_under_rename (n M : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) base_field))
    (hint : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) base_field), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : _ →ₐ[base_field] MvPolynomial (Fin n ⊕ Fin M) base_field).toRingHom (X (Sum.inr j)) ∈ I) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring base_field, V.valuation (p : base_field) < 1 →
      ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) (weierstrass_rational_function_3 V)), χ.Monic ∧
        χ.eval₂ (rename Sum.inl : _ →ₐ[weierstrass_rational_function_3 V] MvPolynomial (Fin n ⊕ Fin M) (weierstrass_rational_function_3 V)).toRingHom (X (Sum.inr j)) ∈ valuation_ideal_model V I := by
  choose χ h_monic_17 hmem using hint
  obtain ⟨m, hm, hlo_168⟩ := finite_family_coeff_integrality (σ := Fin n) (ι := Σ j : Fin M, Fin ((χ j).natDegree + 1))
    (fun q => (χ q.1).coeff q.2)
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV j => ?_⟩
  have hc : ∀ k m', ((χ j).coeff k).coeff m' ∈ V := by
    intro k m'
    by_cases hk : k ≤ (χ j).natDegree
    · exact hlo_168 p hp projection_intertwines_matrix V hV ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩ m'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp
  obtain ⟨χ', hχ', h_loc_17476⟩ := exists_monic_integral_lift V (χ j) (h_monic_17 j) hc
  refine ⟨χ'.map (map (IsLocalRing.residue V)), h_loc_17476.map _, ?_⟩
  set Q := χ'.eval₂ (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom
    (X (Sum.inr j)) with hQ
  have height_linear_forms_le : map V.subtype Q =
      (χ j).eval₂ (rename Sum.inl : _ →ₐ[base_field] MvPolynomial (Fin n ⊕ Fin M) base_field).toRingHom (X (Sum.inr j)) := by
    rw [hQ, map_eval_rename, hχ', map_X]
  have h_loc_3218 : map (IsLocalRing.residue V) Q =
      (χ'.map (map (IsLocalRing.residue V))).eval₂
        (rename Sum.inl : _ →ₐ[weierstrass_rational_function_3 V] MvPolynomial (Fin n ⊕ Fin M) (weierstrass_rational_function_3 V)).toRingHom (X (Sum.inr j)) := by
    rw [hQ, map_eval_rename, map_X]
  rw [← h_loc_3218, ← reduce_lift_eq_residue_map]
  refine Ideal.subset_span ⟨map V.subtype Q, ⟨height_linear_forms_le ▸ hmem j, fun m' => ?_⟩, rfl⟩
  rw [coeff_map]
  exact (Q.coeff m').2

theorem reduction_coeff_eq_residue (V : ValuationSubring base_field) {σ : Type} (P : MvPolynomial σ base_field) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h]
    simp only [valuation_submodule_element, V.zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_polynomial_map_subtype_1 (V : ValuationSubring base_field) {σ : Type} (P : MvPolynomial σ V) :
    reduce_polynomial V (map V.subtype P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [reduction_coeff_eq_residue, coeff_map, coeff_map, ValuationSubring.subtype_apply]
  simp [valuation_submodule_element]

theorem exists_polynomial_of_integral_coeffs (V : ValuationSubring base_field) {σ : Type} (P : MvPolynomial σ base_field)
    (hP : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.subtype P' = P := by
  have h : P ∈ Set.range (map V.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hP m⟩, rfl⟩
  exact h

theorem bind_mem_reduced_ideal (V : ValuationSubring base_field) {σ : Type} (I : Ideal (MvPolynomial σ base_field)) (F : σ → MvPolynomial σ base_field)
    (hc : ∀ i m, (F i).coeff m ∈ V) (hF : ∀ P ∈ I, bind₁ F P ∈ I) :
    ∀ P ∈ valuation_ideal_model V I, bind₁ (fun i => reduce_polynomial V (F i)) P ∈ valuation_ideal_model V I := by
  choose F' hF' using fun i => exists_polynomial_of_integral_coeffs V (F i) (hc i)
  have key : valuation_ideal_model V I ≤ Ideal.comap (bind₁ fun i => reduce_polynomial V (F i)) (valuation_ideal_model V I) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨Q, ⟨h_mem_1752, one_sub_commutes_ad⟩, rfl⟩
    obtain ⟨Q', rfl⟩ := exists_polynomial_of_integral_coeffs V Q one_sub_commutes_ad
    have h_mem_1663 : F = fun i => map V.subtype (F' i) := funext fun i => (hF' i).symm
    have hmem := hF _ h_mem_1752
    rw [h_mem_1663, ← map_bind₁] at hmem
    have h1 : bind₁ (fun i => reduce_polynomial V (F i)) (reduce_polynomial V (map V.subtype Q')) =
        reduce_polynomial V (map V.subtype (bind₁ F' Q')) := by
      have hR : (fun i => reduce_polynomial V (F i)) = fun i => map (IsLocalRing.residue V) (F' i) :=
        funext fun i => by rw [← hF' i, reduce_polynomial_map_subtype_1]
      rw [reduce_polynomial_map_subtype_1, reduce_polynomial_map_subtype_1, map_bind₁, hR]
    rw [SetLike.mem_coe, Ideal.mem_comap, h1]
    refine Ideal.subset_span ⟨_, ⟨hmem, fun m => ?_⟩, rfl⟩
    rw [coeff_map, ValuationSubring.subtype_apply]
    exact ((bind₁ F' Q').coeff m).2
  intro P hP
  exact key hP

theorem valuation_homogeneous_eval_le_1 {k σ Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (O : ValuationSubring Ω) (hO : Over k O) {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m)
    (z : σ → Ω) (B : O.ValueGroup) (hz : ∀ s, O.valuation (z s) ≤ B) :
    O.valuation (aeval z P) ≤ B ^ m := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  have hc : O.valuation (algebraMap k Ω (P.coeff u)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  have exists_weighted_homogeneous_monic_relation : ∑ s ∈ u.support, u s = m := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.1 hu)
  rw [map_mul, map_prod, ← exists_weighted_homogeneous_monic_relation, ← Finset.prod_pow_eq_pow_sum, ← one_mul (∏ s ∈ u.support, B ^ u s)]
  refine mul_le_mul' hc (Finset.prod_le_prod fun s _ => ?_)
  rw [map_pow]
  exact pow_le_pow_left' (hz s) _

theorem valuation_bound_of_monic_relation_1 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {x : Ω}
    {e : ℕ} (b : ℕ → Ω) (T : O.ValueGroup) (hb : ∀ l < e, O.valuation (b (e - l)) ≤ T ^ (e - l))
    (hx : x ^ e + ∑ l ∈ Finset.range e, b (e - l) * x ^ l = 0) : O.valuation x ≤ T := by
  by_contra h'
  have h := not_le.1 h'
  have hx0 : O.valuation x ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hsum : O.valuation (∑ l ∈ Finset.range e, b (e - l) * x ^ l) < O.valuation x ^ e := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hx0) fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [map_mul, map_pow]
    calc O.valuation (b (e - l)) * O.valuation x ^ l ≤ T ^ (e - l) * O.valuation x ^ l :=
          by gcongr; exact hb l hl'
      _ < O.valuation x ^ (e - l) * O.valuation x ^ l :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le (Nat.sub_ne_zero_of_lt hl'))
            (pow_pos (zero_lt_iff.2 hx0) _)
      _ = O.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have hxe : x ^ e = -∑ l ∈ Finset.range e, b (e - l) * x ^ l := eq_neg_of_add_eq_zero_left hx
  rw [← Valuation.map_neg, ← hxe, map_pow] at hsum
  exact lt_irrefl _ hsum

theorem homogeneous_system_specialization {k : Type} [Field k] (n M d : ℕ) (hd : 1 ≤ d) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (hC : HomogeneousPolynomialSystem n M d I F) :
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
      I ≤ eval_eq_zero_of_mapped_theta_vanishing k y → max 1 (sup_coordinate_valuation O fun i => aeval y (F (.inl i))) = max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ d := by
  intro Ω _ _ y O hO hI
  set T := sup_coordinate_valuation O fun i => y (.inl i) with h_arg_14208
  have house_zero_2 : ∀ P ∈ I, aeval y P = 0 := fun P hP => RingHom.mem_ker.1 (hI hP)
  have hleft : ∀ i, O.valuation (y (.inl i)) ≤ T := fun i =>
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)
  have szp_100 : ∀ s, O.valuation (y s) ≤ T := by
    rintro (i | j)
    · exact hleft i
    · obtain ⟨e, a, ha, hmem⟩ := hC.is_algebraic_of_forall_valuation_subrings j
      have h0 := house_zero_2 _ hmem
      simp only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_rename] at h0
      exact valuation_bound_of_monic_relation_1 O (fun l => aeval (y ∘ Sum.inl) (a l)) T
        (fun l _ => valuation_homogeneous_eval_le_1 O hO (ha _) _ T hleft) h0
  have hF : ∀ i, O.valuation (aeval y (F (.inl i))) ≤ sup_coordinate_valuation O fun i => aeval y (F (.inl i)) := fun i =>
    Finset.le_sup (f := fun i => O.valuation (aeval y (F (.inl i)))) (Finset.mem_univ i)
  apply le_antisymm
  · refine max_le (one_le_pow_of_one_le' (le_max_left _ _) d) ?_
    refine le_trans (Finset.sup_le fun i _ => ?_) (pow_le_pow_left' (le_max_right 1 T) d)
    exact valuation_homogeneous_eval_le_1 O hO (hC.induced_element_map _) y T szp_100
  · rcases le_or_gt T 1 with hT | hT
    · rw [max_eq_left hT, one_pow]
      exact le_max_left _ _
    rw [max_eq_right hT.le]
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), T = O.valuation (y (.inl i)) := by
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he | eva_108
      · rw [h_arg_14208, sup_coordinate_valuation, he, Finset.sup_empty] at hT
        exact absurd hT not_lt_bot
      · exact Finset.exists_mem_eq_sup _ eva_108 _
    obtain ⟨N, h_le_4383, hN⟩ := hC.null
    obtain ⟨c, hc, hmem⟩ := hN i
    have h0 := house_zero_2 _ hmem
    simp only [map_sub, map_pow, map_sum, map_mul, aeval_X] at h0
    have hle : T ^ (N - d) * T ^ d ≤ T ^ (N - d) * sup_coordinate_valuation O fun i => aeval y (F (.inl i)) := by
      rw [← pow_add, Nat.sub_add_cancel h_le_4383, hi, ← map_pow, sub_eq_zero.1 h0, ← hi]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul]
      exact mul_le_mul' (valuation_homogeneous_eval_le_1 O hO (hc j) y T szp_100) (hF j)
    exact le_of_mul_le_mul_left hle (pow_pos (zero_lt_one.trans hT) _)

theorem homogeneous_component_mul_homogeneous_3 {σ R : Type} [CommSemiring R] {P Q : MvPolynomial σ R}
    {d N : ℕ} (hQ : Q.IsHomogeneous d) (h_le_4383 : d ≤ N) :
    homogeneousComponent N (P * Q) = homogeneousComponent (N - d) P * Q := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_mul, map_sum]
  have key : ∀ m ∈ Finset.range (P.totalDegree + 1),
      homogeneousComponent N (homogeneousComponent m P * Q) =
        if m = N - d then homogeneousComponent m P * Q else 0 := by
    intro m _
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m P).mul hQ)]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    have h0 : homogeneousComponent (N - d) P = 0 := homogeneousComponent_eq_zero _ _ (by omega)
    rw [h0, zero_mul]

theorem aeval_mul_of_homogeneous_1 {σ R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {P : MvPolynomial σ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : A) (g : σ → A) :
    aeval (fun i => c * g i) P = c ^ m * aeval g P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : ∑ i ∈ u.support, u i = m := by
    have := hP (mem_support_iff.mp hu)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu']
  ring

theorem theta_coordinate_monic_relation (S : DerivationEmbeddingInvariance base_field) (j : Fin S.M) :
    ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) base_field), (∀ l, (a l).IsHomogeneous l) ∧
      (X (Sum.inr j : Fin S.n ⊕ Fin S.M) : MvPolynomial (Fin S.n ⊕ Fin S.M) base_field) ^ e +
        ∑ l ∈ Finset.range e, rename (Sum.inl : Fin S.n → Fin S.n ⊕ Fin S.M) (a (e - l)) *
          X (Sum.inr j : Fin S.n ⊕ Fin S.M) ^ l ∈ S.I := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  refine ⟨χ.natDegree, fun m => homogeneousComponent m (χ.coeff (χ.natDegree - m)),
    fun l => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h := S.hom _ hI χ.natDegree
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hχ.coeff_natDegree, map_one, one_mul,
    map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _), add_comm] at h
  convert h using 2
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [homogeneous_component_mul_homogeneous_3 (isHomogeneous_X_pow _ _) hl.le]
  dsimp only
  rw [Nat.sub_sub_self hl.le]
  simp [rename_homogeneousComponent]

theorem theta_left_coordinate_eq_zero (S : DerivationEmbeddingInvariance base_field) (y : Fin S.n ⊕ Fin S.M → base_field)
    (hy : ∀ P ∈ S.I, aeval y P = 0) (hF : ∀ j, aeval y (S.F (Sum.inl j)) = 0) (i : Fin S.n) :
    y (Sum.inl i) = 0 := by
  classical
  by_contra ht
  let O : ValuationSubring (RatFunc base_field) := (RatFunc.inftyValuation base_field).valuationSubring
  have hC : Over base_field O := by
    intro c
    rw [Valuation.mem_valuationSubring_iff, RatFunc.algebraMap_eq_C]
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.inftyValuation.C _ hc]
  have hX : (RatFunc.X : RatFunc base_field) ∉ O := by
    rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, not_le]
    simp
  let z : Fin S.n ⊕ Fin S.M → RatFunc base_field :=
    fun a => RatFunc.X * algebraMap base_field (RatFunc base_field) (y a)
  have hz : ∀ (P : MvPolynomial (Fin S.n ⊕ Fin S.M) base_field) (m : ℕ), P.IsHomogeneous m →
      aeval y P = 0 → aeval z P = 0 := by
    intro P m hP h0
    rw [aeval_mul_of_homogeneous_1 hP]
    have h1 : aeval (fun a => algebraMap base_field (RatFunc base_field) (y a)) P =
        algebraMap base_field (RatFunc base_field) (aeval y P) := aeval_algebraMap_apply (RatFunc base_field) y P
    rw [h1, h0, map_zero, mul_zero]
  have h_le_6277 : S.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z := by
    intro P hP
    show aeval z P = 0
    rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m _ =>
      hz _ m (homogeneousComponent_isHomogeneous m P) (hy _ (S.hom P hP m))
  have h_loc_4150 : ∀ j, aeval z (S.F (Sum.inl j)) = 0 := fun j => hz _ _ (S.induced_element_map _) (hF j)
  have h_loc_23654 := S.pole (RatFunc base_field) z O hC h_le_6277
  have hleft : max 1 (sup_coordinate_valuation O fun j => aeval z (S.F (Sum.inl j))) = 1 := by
    refine max_eq_left (Finset.sup_le fun j _ => ?_)
    dsimp only
    rw [h_loc_4150 j, map_zero]
    exact zero_le
  have hlt : 1 < O.valuation (z (Sum.inl i)) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    intro hmem
    apply hX
    have hinv : algebraMap base_field (RatFunc base_field) (y (Sum.inl i))⁻¹ ∈ O := hC _
    convert O.mul_mem _ _ hmem hinv using 1
    simp only [z, mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, mul_one]
  have hgt : 1 < max 1 (sup_coordinate_valuation O fun j => z (Sum.inl j)) :=
    lt_max_of_lt_right (lt_of_lt_of_le hlt
      (Finset.le_sup (f := fun j => O.valuation (z (Sum.inl j))) (Finset.mem_univ i)))
  rw [hleft] at h_loc_23654
  exact (one_lt_pow₀ hgt (by have := S.two_le; omega)).ne h_loc_23654

theorem coordinate_pow_mem_sup_span (S : DerivationEmbeddingInvariance base_field) (i : Fin S.n) : ∃ N : ℕ,
    (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) base_field) ^ N ∈
      S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j)) := by
  have h : (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) base_field) ∈
      (S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := base_field), mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_X]
    refine theta_left_coordinate_eq_zero S y (fun P hP => ?_) (fun j => ?_) i
    · exact hy P (Ideal.mem_sup_left hP)
    · exact hy _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
  exact h

theorem induced_homogeneous_polynomial_system (S : DerivationEmbeddingInvariance base_field) : HomogeneousPolynomialSystem S.n S.M S.d S.I S.F where
  induced_element_map _ := S.induced_element_map _
  is_algebraic_of_forall_valuation_subrings j := theta_coordinate_monic_relation S j
  null := by
    choose N hN using coordinate_pow_mem_sup_span S
    refine ⟨S.d + ∑ i, N i, Nat.le_add_right _ _, fun i => ?_⟩
    have hle : N i ≤ S.d + ∑ i, N i :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (Nat.le_add_left _ _)
    have hmem : (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) base_field) ^ (S.d + ∑ i, N i) ∈
        S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j)) := by
      rw [← Nat.sub_add_cancel hle, pow_add]
      exact Ideal.mul_mem_left _ _ (hN i)
    obtain ⟨h, hh, g, hg, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
    refine ⟨fun j => homogeneousComponent (S.d + ∑ i, N i - S.d) (b j),
      fun j => homogeneousComponent_isHomogeneous _ _, ?_⟩
    have hcomp := congrArg (homogeneousComponent (S.d + ∑ i, N i)) hsum
    rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _)] at hcomp
    simp only [homogeneous_component_mul_homogeneous_3 (S.induced_element_map _) (Nat.le_add_right _ _)] at hcomp
    rw [← hcomp, add_sub_cancel_right]
    exact S.hom h hh _

theorem valuation_submodule_element_algebra_map (V : ValuationSubring base_field) (x : V) :
    valuation_submodule_element V (algebraMap V base_field x) = IsLocalRing.residue V x := by
  simp [valuation_submodule_element]

theorem reduce_polynomial_coeff_eq_valuation_element (V : ValuationSubring base_field) {ι : Type} (P : MvPolynomial ι base_field)
    (m : ι →₀ ℕ) : (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  by_cases h : m ∈ P.support
  · simp [reduce_polynomial, coeff_monomial, h]
  · have h0 : P.coeff m = 0 := notMem_support_iff.mp h
    have hz : valuation_submodule_element V 0 = 0 := by
      simpa using valuation_submodule_element_algebra_map V 0
    simp [reduce_polynomial, coeff_monomial, h, h0, hz]

theorem homogeneous_reduce_polynomial (V : ValuationSubring base_field) {ι : Type} {P : MvPolynomial ι base_field}
    {k : ℕ} (h : P.IsHomogeneous k) : (reduce_polynomial V P).IsHomogeneous k := by
  intro m hm
  apply h
  intro h0
  apply hm
  rw [reduce_polynomial_coeff_eq_valuation_element, h0]
  simpa using valuation_submodule_element_algebra_map V 0

theorem reduce_map_eq_residue (V : ValuationSubring base_field) {ι : Type} (Q : MvPolynomial ι V) :
    reduce_polynomial V (map (algebraMap V base_field) Q) = map (IsLocalRing.residue V) Q := by
  ext m
  rw [reduce_polynomial_coeff_eq_valuation_element, coeff_map, coeff_map, valuation_submodule_element_algebra_map]

theorem exists_polynomial_lift_of_integral_coeffs (V : ValuationSubring base_field) {ι : Type} (P : MvPolynomial ι base_field)
    (h : ∀ m, P.coeff m ∈ V) : ∃ Q : MvPolynomial ι V, map (algebraMap V base_field) Q = P := by
  have hP : P ∈ Set.range (map (algebraMap V base_field)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, h m⟩, rfl⟩
  exact hP

theorem residue_map_mem_ideal_model (V : ValuationSubring base_field) {σ : Type} (I : Ideal (MvPolynomial σ base_field))
    (Q : MvPolynomial σ V) (h : map (algebraMap V base_field) Q ∈ I) : map (IsLocalRing.residue V) Q ∈ valuation_ideal_model V I := by
  rw [← reduce_map_eq_residue]
  refine Ideal.subset_span ⟨_, ⟨h, fun m => ?_⟩, rfl⟩
  rw [coeff_map]
  exact (Q.coeff m).2

theorem homogeneous_system_good_reduction {n M d : ℕ} (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) base_field))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) base_field) (hC : HomogeneousPolynomialSystem n M d I F) : ∃ m : ℕ, 0 < m ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring base_field, V.valuation (p : base_field) < 1 →
      HomogeneousPolynomialSystem n M d (valuation_ideal_model V I) (fun i => reduce_polynomial V (F i)) := by
  classical
  obtain ⟨hF, hI, N, h_le_4383, hN⟩ := hC
  choose e a ha hae using hI
  choose c hc hce using hN
  obtain ⟨m₁, hm₁, h₁⟩ := finite_family_coeff_integrality (Sum.elim F (fun x : Fin n × Fin n => c x.1 x.2))
  obtain ⟨m₂, hm₂, h₂⟩ := finite_family_coeff_integrality (fun x : Σ j : Fin M, Fin (e j + 1) => a x.1 x.2)
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := not_dvd_factors_of_not_dvd_mul projection_intertwines_matrix
  have h_le_6571 : ∀ i m, (F i).coeff m ∈ V := fun i => h₁ p hp hp₁ V hV (Sum.inl i)
  have h_mem_256 : ∀ i k m, (c i k).coeff m ∈ V := fun i k => h₁ p hp hp₁ V hV (Sum.inr (i, k))
  have h_subset_92 : ∀ j l, l ≤ e j → ∀ m, (a j l).coeff m ∈ V := fun j l hl =>
    h₂ p hp hp₂ V hV ⟨j, ⟨l, Nat.lt_succ_of_le hl⟩⟩
  refine ⟨fun i => homogeneous_reduce_polynomial V (hF i), fun j => ?_, ⟨N, h_le_4383, fun i => ?_⟩⟩
  · have hlift : ∀ l, ∃ Q : MvPolynomial (Fin n) V, l ≤ e j → map (algebraMap V base_field) Q = a j l := by
      intro l
      by_cases hl : l ≤ e j
      · obtain ⟨Q, hQ⟩ := exists_polynomial_lift_of_integral_coeffs V _ (h_subset_92 j l hl)
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose A hA using hlift
    refine ⟨e j, fun l => reduce_polynomial V (a j l), fun l => homogeneous_reduce_polynomial V (ha j l), ?_⟩
    have hmem := residue_map_mem_ideal_model V I
      (X (Sum.inr j) ^ e j + ∑ l ∈ Finset.range (e j), rename Sum.inl (A (e j - l)) * X (Sum.inr j) ^ l)
      (by
        simp only [map_add, map_sum, map_mul, map_pow, map_X, map_rename]
        convert hae j using 2
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hA _ (Nat.sub_le _ _)])
    simp only [map_add, map_sum, map_mul, map_pow, map_X, map_rename] at hmem
    rw [Finset.sum_congr rfl fun l _ => by rw [← reduce_map_eq_residue, hA (e j - l) (Nat.sub_le _ _)]]
      at hmem
    exact hmem
  · choose C hC' using fun k => exists_polynomial_lift_of_integral_coeffs V _ (h_mem_256 i k)
    choose G hG using fun k => exists_polynomial_lift_of_integral_coeffs V _ (h_le_6571 (Sum.inl k))
    refine ⟨fun k => reduce_polynomial V (c i k), fun k => homogeneous_reduce_polynomial V (hc i k), ?_⟩
    have hmem := residue_map_mem_ideal_model V I (X (Sum.inl i) ^ N - ∑ k, C k * G k)
      (by
        simp only [map_sub, map_sum, map_mul, map_pow, map_X, hC', hG]
        exact hce i)
    simp only [map_sub, map_sum, map_mul, map_pow, map_X] at hmem
    rw [Finset.sum_congr rfl fun k _ => by rw [← reduce_map_eq_residue, ← reduce_map_eq_residue, hC', hG]]
      at hmem
    exact hmem
