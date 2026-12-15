import P.DistLeOfRareResidueError_M31223
import P.NumberFieldPolynomialConditionHolds_M00915

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem prime_lies_over_and_mem (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)) :
    q.IsPrime ∧ q.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ∧ ((P : ℕ) : 𝓞 𝔽) ∈ q := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hp0 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simp [P.2.ne_zero]
  obtain ⟨hpr, hlo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  refine ⟨hpr, hlo, ?_⟩
  have h : ((P : ℕ) : ℤ) ∈ q.under ℤ := by
    rw [← Ideal.over_def q (Ideal.span {((P : ℕ) : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  simpa using h

private theorem unramified_prime_not_in_square (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2 := by
  obtain ⟨hpr, hlo, hP⟩ := prime_lies_over_and_mem P hq
  have hS : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) =
      Ideal.span {((P : ℕ) : 𝓞 𝔽)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hS0 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := by
    rw [hS]
    simp [P.2.ne_zero]
  have tan_101 : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  intro hsq
  have hdvd : q ^ 2 ∣ (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) := by
    rw [hS, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hsq
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime tan_101 hpr).irreducible hS0,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ q hS0,
        he] at h2
  norm_num at h2

private theorem exists_witt_lifts_of_unramified (lift : exists_witt_lift_of_residue_map) (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_ring P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s,
        RingHom.ker (Pair.exists_residue_specialization ⟨P, τ⟩) = q := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hsq := unramified_prime_not_in_square P hq he
  obtain ⟨hpr, hlo, hP⟩ := prime_lies_over_and_mem P hq
  have tan_101 : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  have : q.IsMaximal := hpr.isMaximal tan_101
  let : Field (𝓞 𝔽 ⧸ q) := Ideal.Quotient.field q
  have : CharP (𝓞 𝔽 ⧸ q) P := by
    refine (CharP.charP_iff_prime_eq_zero P.2).mpr ?_
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ q) := ZMod.algebra _ _
  have : Module.Finite (ZMod P) (𝓞 𝔽 ⧸ q) := Module.Finite.of_finite
  have hf : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ q) = q.inertiaDeg ℤ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ q)
    have h2 := Ideal.pow_inertiaDeg (P : ℕ) q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, Nat.card_zmod] at h2
    exact Nat.pow_right_injective P.2.two_le h2.symm
  let ψ : (𝓞 𝔽 ⧸ q →ₐ[ZMod P] prime_field_alg_closure P) → (𝓞 𝔽 →+* prime_field_alg_closure P) := fun φ =>
    (φ : 𝓞 𝔽 ⧸ q →+* prime_field_alg_closure P).comp (Ideal.Quotient.mk q)
  have exists_det_difference_representation : ∀ φ, RingHom.ker (ψ φ) = q := by
    intro φ
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot (φ : 𝓞 𝔽 ⧸ q →+* prime_field_alg_closure P)).mp
        (RingHom.injective _),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hψ : Function.Injective ψ := by
    intro φ₁ φ₂ h
    refine AlgHom.coe_ringHom_injective (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h y
  have hlift : ∀ φ, ∃ τ : 𝓞 𝔽 →+* witt_vector_ring P, Pair.exists_residue_specialization ⟨P, τ⟩ = ψ φ := fun φ =>
    lift 𝔽 P (ψ φ) (by rw [exists_det_difference_representation]; exact hsq)
  choose t ht using hlift
  have h_inj_117 : Function.Injective t := fun φ₁ φ₂ h => hψ (by rw [← ht, ← ht, h])
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ h_inj_117, Finset.card_univ, AlgHom.card, hf]
  · intro τ hτ
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [ht, exists_det_difference_representation]

theorem witt_lift_count_lower_bound (lift : exists_witt_lift_of_residue_map) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_ring P),
      ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
        (if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) ≤ s.card := by
  classical
  let S := (IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)).filter
    (fun q => q.ramificationIdx ℤ = 1)
  have key : ∀ q ∈ S, ∃ s : Finset (𝓞 𝔽 →+* witt_vector_ring P),
      s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.exists_residue_specialization ⟨P, τ⟩) = q := fun q hq =>
    exists_witt_lifts_of_unramified lift P (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  choose F hF using key
  refine ⟨S.attach.biUnion fun q => F q.1 q.2, ?_⟩
  rw [Finset.card_biUnion, ← Finset.sum_filter, ← Finset.sum_attach S]
  · exact le_of_eq (Finset.sum_congr rfl fun q _ => (hF q.1 q.2).1.symm)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hab (Subtype.ext ?_)
    rw [← (hF a.1 a.2).2 τ h1, (hF b.1 b.2).2 τ h2]

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem exists_witt_homs_discr_bound (lift : exists_witt_lift_of_residue_map) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_ring P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := witt_lift_count_lower_bound (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := ramified_degree_le_twice_discriminant_val (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
          ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

theorem prime_condition_over_number_fields : number_field_prime_condition_20 := fun prime lift _ _ _ =>
  ⟨fun P s => card_witt_homs_le_finrank P s, fun P => exists_witt_homs_discr_bound lift P,
    fun P a s ha hs => card_nonunit_homs_le_norm_val prime P a s ha hs⟩

end w_arith.AllDegreesForm_1

end
