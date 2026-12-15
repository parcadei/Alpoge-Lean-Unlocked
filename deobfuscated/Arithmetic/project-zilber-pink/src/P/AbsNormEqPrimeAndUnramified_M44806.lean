module

public import P.GaloisPrimeWeightCondition_M48539
public import P.KerMaximalAndLiesOver_M07723

@[expose] public section

namespace com_125

open Real Filter NumberField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem abs_norm_eq_prime_and_unramified {P : ℕ} (hP : P ∈ exceptional_primes L) {𝔓 : Ideal (𝓞 L)}
    (h_prime_20 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    Ideal.absNorm 𝔓 = P ∧ ¬ (P : ℤ) ∣ discr L := by
  obtain ⟨hPp, h1⟩ := hP
  unfold galois_prime_weight at h1
  split_ifs at h1 with hc
  swap
  · exact absurd h1 zero_ne_one
  refine ⟨?_, hc.2⟩
  have hB : Finite {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} :=
    (finite_primes_over_rational_prime (L := L) P).to_subtype
  have eva_108 : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    exact zero_ne_one h1
  rw [div_eq_one_iff_eq eva_108, Nat.cast_inj] at h1
  let f : {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
      IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) Q} →
      {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} := fun Q => ⟨Q.1, Q.2.1⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (by
    have := congrArg (fun Q => Q.1) hab
    simpa [f] using this)
  obtain ⟨a, ha⟩ := (hf.bijective_of_nat_card_le h1.ge).2 ⟨𝔓, h_prime_20⟩
  have ha' : a.1 = 𝔓 := congrArg Subtype.val ha
  have hF := a.2.2
  rw [ha'] at hF
  exact (one_is_arith_frob_iff_norm hPp h_prime_20).1 hF

omit [IsGalois ℚ L] in
theorem exists_residue_hom_ker_eq_prime {P : ℕ} [hPf : Fact P.Prime] {𝔓 : Ideal (𝓞 L)}
    (h_prime_20 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  have hP := hPf.out
  have hmax := is_maximal_of_mem_primes_over hP h_prime_20
  have := finite_quotient_of_mem_primes_over hP h_prime_20
  let := Ideal.Quotient.field 𝔓
  have h_loc_5735 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have := h_prime_20.2
    have h := Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})
    have hm : (P : ℤ) ∈ 𝔓.under ℤ := by rw [← h]; exact Ideal.subset_span rfl
    simpa [Ideal.under, Ideal.mem_comap] using hm
  have : CharP (𝓞 L ⧸ 𝔓) P := by
    refine (CharP.charP_iff_prime_eq_zero hP).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simpa using h_loc_5735
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  let j := IsAlgClosed.lift (R := ZMod P) (S := 𝓞 L ⧸ 𝔓) (M := AlgebraicClosure (ZMod P))
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk 𝔓), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ j.toRingHom.injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem frobenius_density_eq_embedding_ratio {P : ℕ} [Fact P.Prime] (hd : ¬ (P : ℤ) ∣ discr L)
    (σ : L ≃ₐ[ℚ] L) :
    galois_prime_weight L σ P =
      (Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P} : ℝ) /
        Module.finrank ℚ L := by
  classical
  have hP : P.Prime := Fact.out
  let h_ne_99 := (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)
  let T := {Q : Ideal (𝓞 L) // Q ∈ h_ne_99 ∧ IsArithFrobAt ℤ σ Q}
  let S := {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P}
  have exists_det_difference_representation : ∀ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι ∈ h_ne_99 := fun ι =>
    ⟨(com_125.Field.ker_maximal_and_lies_over P ι).1.isPrime, (com_125.Field.ker_maximal_and_lies_over P ι).2⟩
  let g : S → T := fun ι =>
    ⟨RingHom.ker ι.1, exists_det_difference_representation ι.1, (com_125.Field.map_eq_pow_iff_arith_frob P ι.1 σ).1 ι.2⟩
  have hlo_133 : ∀ Q : T, Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ ∧
      Finite {ι : S // g ι = Q} := by
    intro Q
    obtain ⟨ι₀, h_inj_177⟩ := exists_residue_hom_ker_eq_prime (L := L) Q.2.1
    let e : {ι : S // g ι = Q} ≃
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} :=
      { toFun := fun ι => ⟨ι.1.1, by
          have h := congrArg Subtype.val ι.2
          simp only [g] at h
          change RingHom.ker ι.1.1 = RingHom.ker ι₀
          rw [h, h_inj_177]⟩
        invFun := fun ι => ⟨⟨ι.1, (com_125.Field.map_eq_pow_iff_arith_frob P ι.1 σ).2 (by
            have h : RingHom.ker ι.1 = Q.1 := by rw [ι.2, h_inj_177]
            rw [h]; exact Q.2.2)⟩, Subtype.ext (by
            change RingHom.ker ι.1 = Q.1
            rw [ι.2, h_inj_177])⟩
        left_inv := fun ι => rfl
        right_inv := fun ι => rfl }
    have hinj := com_125.Field.frobenius_iterate_embedding_family P ι₀
    have h_loc_4613 := com_125.Field.range_iterate_frobenius P ι₀
    have hcard : Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ := by
      rw [Nat.card_congr e, h_loc_4613, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_fin, h_inj_177]
    refine ⟨hcard, ?_⟩
    have : Finite (Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀)) := Set.finite_range _
    rw [← h_loc_4613] at this
    exact Finite.of_equiv _ e.symm
  have hTfin : Finite T :=
    ((finite_primes_over_rational_prime (L := L) P).subset fun Q hQ => hQ.1).to_subtype
  have : Fintype T := Fintype.ofFinite T
  have : ∀ Q : T, Finite {ι : S // g ι = Q} := fun Q => (hlo_133 Q).2
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    exact Finset.sum_congr rfl fun Q _ => (hlo_133 Q).1
  have hg : ∀ Q : T, Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_99} * Q.1.inertiaDeg ℤ =
      Module.finrank ℚ L := fun Q => card_primes_mul_inertia_degree hP hd Q.2.1
  have hmul : Nat.card S * Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_99} =
      Nat.card T * Module.finrank ℚ L := by
    rw [hS, Finset.sum_mul]
    calc ∑ Q : T, Q.1.inertiaDeg ℤ * Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_99}
        = ∑ _Q : T, Module.finrank ℚ L :=
          Finset.sum_congr rfl fun Q _ => by rw [mul_comm]; exact hg Q
      _ = Nat.card T * Module.finrank ℚ L := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hB : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_99} : ℝ) ≠ 0 := by
    exact_mod_cast card_primes_over_ne_zero hP
  have has_matrix_derivative_at_ratio : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  unfold galois_prime_weight
  simp only [hP, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [div_eq_div_iff hB has_matrix_derivative_at_ratio]
  exact_mod_cast (by rw [mul_comm (Nat.card T)] at hmul; linarith [hmul] : _ = _)

end com_125
