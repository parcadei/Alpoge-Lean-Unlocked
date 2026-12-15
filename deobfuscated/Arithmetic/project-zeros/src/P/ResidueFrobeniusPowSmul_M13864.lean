module

public import P.ExistsResidueSpecialization_M80458
public import P.AbsNormEqPowAndDegreeBounds_M16074

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_norm_eq_prime_coordinate (p : PadicComplexValuation L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.pol_102 = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  obtain ⟨hN, -, -⟩ := com_125.Field.Quantitative_1.subspace_bound_condition.abs_norm_eq_pow_and_degree_bounds p
  haveI hmax : (RingHom.ker p.1.ι).IsMaximal := (ker_maximal_and_lies_over (L := L) (p.1.P : ℕ) p.1.ι).1
  letI : Field (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.field _
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Ideal.absNorm p.1.pol_102 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have eva_108 : Ideal.absNorm p.1.pol_102 ≠ 0 := by
    rw [hN]
    exact pow_ne_zero _ p.1.P.2.ne_zero
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (hcard ▸ eva_108)
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk (RingHom.ker p.1.ι) a)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 := congrArg (RingHom.kerLift p.1.ι) h1
  rwa [map_pow, RingHom.kerLift_mk] at h2

theorem residue_frobenius_pow_smul (E : BlowupSequenceOpenCover L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.DifferentialGeneratingSystem ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, E.frob, ih, ← pow_mul, ← pow_succ]

theorem automorphism_eq_one_of_fixes_embedding (E : BlowupSequenceOpenCover L) (ρ : L ≃ₐ[ℚ] L) (h : ∀ a : 𝓞 L, E.p.1.ι (ρ • a) = E.p.1.ι a) :
    ρ = 1 := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  obtain ⟨σ₀, -, huniq⟩ := exists_unique_frobenius (L := L) (E.p.1.P : ℕ) E.p.2 E.p.1.ι
  have h1 : ∀ x : 𝓞 L, E.p.1.ι ((ρ * E.DifferentialGeneratingSystem) • x) = E.p.1.ι x ^ (E.p.1.P : ℕ) := fun x => by
    rw [mul_smul, h, E.frob]
  have h2 : ρ * E.DifferentialGeneratingSystem = 1 * E.DifferentialGeneratingSystem :=
    ((huniq _ h1).trans (huniq _ E.frob).symm).trans (one_mul _).symm
  exact mul_right_cancel h2

theorem exists_bounded_order_exponent (E : BlowupSequenceOpenCover L) (f : ℕ) (hf : Ideal.absNorm E.p.1.pol_102 = E.P ^ f) :
    E.DifferentialGeneratingSystem ^ f = 1 ∧ f ≤ Fintype.card E.w.D := by
  obtain ⟨hN, -, hle⟩ := com_125.Field.Quantitative_1.subspace_bound_condition.abs_norm_eq_pow_and_degree_bounds E.p
  have hfd : prime_ideal_index L E.p.1.P E.p.1.pol_102 = f :=
    Nat.pow_right_injective E.p.1.P.2.two_le (hN.symm.trans hf)
  refine ⟨E.automorphism_eq_one_of_fixes_embedding _ fun a => ?_, ?_⟩
  · rw [residue_frobenius_pow_smul]
    have h := abs_norm_eq_prime_coordinate E.p a
    rwa [hf] at h
  · rw [← Module.finrank_eq_card_basis E.w.b, ← hfd]
    exact hle

theorem exists_frobenius_power_eq (E : BlowupSequenceOpenCover L) (τ τ' : L ≃ₐ[ℚ] L)
    (h : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :
    ∃ c : ℕ, τ' = E.DifferentialGeneratingSystem ^ c * τ := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  have hm := (Set.ext_iff.mp (range_iterate_frobenius (L := L) (E.p.1.P : ℕ)
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)))
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).mp h.symm
  obtain ⟨i, hi⟩ := hm
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a : 𝓞 L, E.p.1.ι (τ' • a) = E.p.1.ι ((E.DifferentialGeneratingSystem ^ (i : ℕ) * τ) • a) := fun a => by
    have hx := RingHom.congr_fun hi a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, iterateFrobenius_def] at hx
    rw [mul_smul, residue_frobenius_pow_smul, ← hx]
  refine ⟨i, ?_⟩
  have hρ := E.automorphism_eq_one_of_fixes_embedding (τ' * (E.DifferentialGeneratingSystem ^ (i : ℕ) * τ)⁻¹) fun b => by
    rw [mul_smul, exists_ad_nilpotent_eigenvector_of_row_pairings, smul_inv_smul]
  exact mul_inv_eq_one.mp hρ

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

