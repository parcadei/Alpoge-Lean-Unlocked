module
public import P.FinitePowerSumBound_M64041

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_absolute_value
open MvPolynomial w_arith.V.EffectiveForm_1

theorem eval_option_equiv_left_2 {K ι : Type} [CommRing K] [Algebra ℚ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) ℚ) :
    (optionEquivLeft ℚ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_map_int_cast_1 {K σ : Type} [CommRing K] [Algebra ℚ K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x (P.map (Int.castRingHom ℚ)) = aeval x P := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem bounded_polynomial_specialization_4 {K : Type} [Field K] [CharZero K] {r : ℕ} (y : Fin r → K)
    (hy : AlgebraicIndependent ℚ y) (u : K) (hu : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u) {b : ℕ}
    {R : MvPolynomial (Option (Fin r)) ℤ} (hR : Bounded_1 b R) (hlo_118 : R ≠ 0)
    (h_loc_7275 : aeval (fun o : Option (Fin r) => o.elim u y) R = 0) :
    ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded_1 ((b + 2) ^ (r + 3)) P ∧
      aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
      (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
        P.map (Int.castRingHom ℚ) ∣ Q) ∧
      ∀ (L : Type) [Field L] [CharZero L] (y' : Fin r → L), ∃ s : Finset L, s.card ≤ b ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
  classical
  let A := MvPolynomial (Fin r) ℚ
  letI : Algebra A K := (aeval y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := algebraicIndependent_iff_injective_aeval.1 hy
  have hint : IsIntegral A u := by
    obtain ⟨p, hm, hp⟩ := hu
    refine ⟨p.map hy.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hy.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  set m := minpoly A u with h_loc_5267
  set e := optionEquivLeft ℚ (Fin r)
  have exi_115 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = Polynomial.aeval u (e Q) := fun Q => by
    rw [Polynomial.aeval_def]
    exact (eval_option_equiv_left_2 y u Q).symm
  have hdvd : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → m ∣ e Q := fun Q hQ =>
    minpoly.isIntegrallyClosed_dvd hint (p := e Q) (by rw [← exi_115]; exact hQ)
  have h_loc_24136 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → e.symm m ∣ Q := fun Q hQ => by
    obtain ⟨S, hS⟩ := hdvd Q hQ
    exact ⟨e.symm S, by apply e.injective; simp [hS]⟩
  set R' := R.map (Int.castRingHom ℚ)
  have h_loc_24105 : aeval (fun o : Option (Fin r) => o.elim u y) R' = 0 := by rw [aeval_map_int_cast_1]; exact h_loc_7275
  have h_ne_zero_650 : R' ≠ 0 := fun h => hlo_118 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa [R'] using h))
  obtain ⟨P, c, hc, hPc, hPb⟩ := exists_bounded_integral_multiple hR hlo_118 (h_loc_24136 R' h_loc_24105)
  rw [Fintype.card_option, Fintype.card_fin] at hPb
  have hunit : IsUnit (C c : MvPolynomial (Option (Fin r)) ℚ) := (isUnit_iff_ne_zero.mpr hc).map C
  have h_loc_19757 : ∀ x : Option (Fin r) → K, aeval x P = c • aeval x (e.symm m) := fun x => by
    rw [← aeval_map_int_cast_1, hPc, map_mul, aeval_C, Algebra.smul_def]
  refine ⟨P, hPb, ?_, fun Q hQ => ?_, fun L _ _ y' => ?_⟩
  · rw [h_loc_19757, exi_115, AlgEquiv.apply_symm_apply, minpoly.aeval, smul_zero]
  · rw [hPc]
    exact hunit.mul_left_dvd.mpr (h_loc_24136 Q hQ)
  ·
    let φ : A →+* L := (aeval y' : A →ₐ[ℚ] L).toRingHom
    let p : Polynomial L := (Polynomial.C (c : L)) * m.map φ
    have h_monic_17 : (m.map φ).Monic := (minpoly.monic hint).map φ
    have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hc)) h_monic_17.ne_zero
    have h_loc_10117 : ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = p.eval α := fun α => by
      rw [← aeval_map_int_cast_1, hPc, map_mul, aeval_C, ← eval_option_equiv_left_2 y' α, AlgEquiv.apply_symm_apply]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, eq_ratCast]
      rfl
    have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ b := by
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast hc), (minpoly.monic hint).natDegree_map φ]
      have eva_108 : e R' ≠ 0 := fun h => h_ne_zero_650 (e.injective (by simpa using h))
      refine (Polynomial.natDegree_le_of_dvd (hdvd R' h_loc_24105) eva_108).trans ?_
      rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hR.1)
    refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans exists_weighted_homogeneous_monic_relation),
      fun α hα => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, ← h_loc_10117]
    exact hα

end Corollaries_1.LogCotangent_1.has_absolute_value
