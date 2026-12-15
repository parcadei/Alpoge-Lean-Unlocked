module

public import P.FinitePrimesOverRationalPrime_M02247

@[expose] public section

namespace com_125

open NumberField Ideal

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] (K : IntermediateField ℚ L)

theorem is_galois_group_fixing_integers : IsGaloisGroup K.fixingSubgroup (𝓞 K) (𝓞 L) := by
  have : IsGaloisGroup K.fixingSubgroup K L := IsGaloisGroup.intermediateField (L ≃ₐ[ℚ] L) ℚ L K
  exact IsGaloisGroup.of_isFractionRing K.fixingSubgroup (𝓞 K) (𝓞 L) K L

omit [IsGalois ℚ L] in
theorem under_mem_primes_over {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    P.under (𝓞 K) ∈ (span {(p : ℤ)}).primesOver (𝓞 K) := by
  have := hP.1
  have := hP.2
  refine ⟨IsPrime.under _ P, ⟨?_⟩⟩
  rw [Ideal.under_under]
  exact Ideal.over_def P _

theorem abs_norm_under_of_fixing_frobenius {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L))
    (h : ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P) : absNorm (P.under (𝓞 K)) = p := by
  obtain ⟨c, hc, hF⟩ := h
  have := is_galois_group_fixing_integers K
  rw [abs_norm_eq_prime_iff_frobenius hp (under_mem_primes_over K hP)]
  intro y
  have h1 := hF (algebraMap (𝓞 K) (𝓞 L) y)
  rw [MulSemiringAction.toAlgHom_apply, card_under_prime hP] at h1
  have e : c • algebraMap (𝓞 K) (𝓞 L) y = algebraMap (𝓞 K) (𝓞 L) y :=
    smul_algebraMap (⟨c, hc⟩ : K.fixingSubgroup) y
  rw [e, ← map_pow, ← map_sub] at h1
  exact h1

theorem exists_fixing_frobenius_of_abs_norm {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) (hn : absNorm (P.under (𝓞 K)) = p) :
    ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P := by
  have := hP.1
  have := finite_quotient_of_mem_primes_over hp hP
  have := is_galois_group_fixing_integers K
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) K.fixingSubgroup P
  refine ⟨τ, τ.2, fun x => ?_⟩
  have h := hτ x
  have e1 : Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hn]
  rw [MulSemiringAction.toAlgHom_apply, e1] at h
  rw [MulSemiringAction.toAlgHom_apply, card_under_prime hP]
  exact h

theorem card_primes_over_norm_prime {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) {𝔭 : Ideal (𝓞 K)} (h_prime_4 : 𝔭 ∈ (span {(p : ℤ)}).primesOver (𝓞 K))
    (hn : absNorm 𝔭 = p) {P : Ideal (𝓞 L)} (hP : P ∈ 𝔭.primesOver (𝓞 L)) :
    Nat.card {Q : Ideal (𝓞 L) // Q ∈ 𝔭.primesOver (𝓞 L)} * P.inertiaDeg ℤ =
      Nat.card K.fixingSubgroup := by
  have := h_prime_4.1
  have := h_prime_4.2
  have := hP.1
  have := hP.2
  have := prime_span_is_maximal hp
  have : P.LiesOver (span {(p : ℤ)}) := LiesOver.trans P 𝔭 (span {(p : ℤ)})
  have hPL : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) := ⟨hP.1, this⟩
  have := is_galois_group_fixing_integers K
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) 𝔭 :=
    Algebra.HasSeparableResidueFieldsAt.tower_top (span {(p : ℤ)}) 𝔭
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := K.fixingSubgroup) 𝔭 P
  have hI : P.inertia K.fixingSubgroup = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ => ?_
    have h1 : (τ : L ≃ₐ[ℚ] L) ∈ P.inertia (L ≃ₐ[ℚ] L) :=
      Ideal.mem_inertia.mpr fun x => Ideal.mem_inertia.mp hτ x
    rw [inertia_eq_bot hp hd hPL, Subgroup.mem_bot] at h1
    exact Subtype.ext h1
  have h_loc_23861 : 𝔭.inertiaDeg ℤ = 1 := by
    have e := Ideal.pow_inertiaDeg p 𝔭
    rw [hn] at e
    exact Nat.pow_right_injective hp.two_le (e.trans (pow_one p).symm)
  rw [hI, Subgroup.card_bot, mul_one] at h
  rw [Ideal.inertiaDeg_tower (R := ℤ) 𝔭 P, h_loc_23861, one_mul, ← h, ← Nat.card_coe_set_eq]

theorem exists_prime_over_with_fixing_frobenius {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    {P₀ : Ideal (𝓞 L)} (hP₀ : P₀ ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} * P₀.inertiaDeg ℤ =
      prime_field_degree K p * Nat.card K.fixingSubgroup := by
  have := prime_span_is_maximal hp
  have := hP₀.1
  have := hP₀.2
  have := is_galois_group_fixing_integers K
  have : Finite {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (span {(p : ℤ)}).primesOver (𝓞 K)} :=
    (finite_primes_over_rational_prime (L := K) p).to_subtype
  have : Finite {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p} :=
    Finite.of_injective (fun 𝔭 => (⟨𝔭.1, mem_primes_over_of_abs_norm_eq hp 𝔭.2.1 𝔭.2.2⟩ :
        {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (span {(p : ℤ)}).primesOver (𝓞 K)}))
      fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  have := Fintype.ofFinite {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p}
  have : Finite {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
    (finite_primes_over_rational_prime (L := L) p).to_subtype
  have : Finite {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} :=
    Finite.of_injective
      (fun P => (⟨P.1, P.2.1⟩ : {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)}))
      fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  let g : {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} →
      {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p} := fun P =>
    ⟨P.1.under (𝓞 K), (under_mem_primes_over K P.2.1).1,
      abs_norm_under_of_fixing_frobenius K hp P.2.1 P.2.2⟩
  have hlo_133 : ∀ 𝔮 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p},
      Nat.card {x // g x = 𝔮} = Nat.card {Q : Ideal (𝓞 L) // Q ∈ 𝔮.1.primesOver (𝓞 L)} := by
    intro 𝔮
    have h_loc_21654 := mem_primes_over_of_abs_norm_eq hp 𝔮.2.1 𝔮.2.2
    have := h_loc_21654.2
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2.1.1, ⟨by
            have h' := congrArg Subtype.val x.2
            exact h'.symm⟩⟩
        invFun := fun Q => ⟨⟨Q.1, ?_, ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have := Q.2.1
      have := Q.2.2
      exact ⟨Q.2.1, LiesOver.trans Q.1 𝔮.1 (span {(p : ℤ)})⟩
    · have := Q.2.1
      have := Q.2.2
      have h_loc_23428 : Q.1 ∈ (span {(p : ℤ)}).primesOver (𝓞 L) :=
        ⟨Q.2.1, LiesOver.trans Q.1 𝔮.1 (span {(p : ℤ)})⟩
      refine exists_fixing_frobenius_of_abs_norm K hp h_loc_23428 ?_
      rw [← Ideal.over_def Q.1 𝔮.1]
      exact 𝔮.2.2
    · have := Q.2.2
      exact Subtype.ext (Ideal.over_def Q.1 𝔮.1).symm
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ 𝔮 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p},
      Nat.card {Q : Ideal (𝓞 L) // Q ∈ 𝔮.1.primesOver (𝓞 L)} * P₀.inertiaDeg ℤ =
        Nat.card K.fixingSubgroup := by
    intro 𝔮
    have h_loc_21654 := mem_primes_over_of_abs_norm_eq hp 𝔮.2.1 𝔮.2.2
    have := h_loc_21654.1
    have := h_loc_21654.2
    obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (𝔮.1.primesOver (𝓞 L)))
    have := hQ.1
    have := hQ.2
    have : Q.LiesOver (span {(p : ℤ)}) := LiesOver.trans Q 𝔮.1 (span {(p : ℤ)})
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ Q (L ≃ₐ[ℚ] L)]
    exact card_primes_over_norm_prime K hp hd h_loc_21654 𝔮.2.2 hQ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, Finset.sum_mul]
  simp_rw [hlo_133, exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, prime_field_degree, ← Nat.card_eq_fintype_card]

end com_125
