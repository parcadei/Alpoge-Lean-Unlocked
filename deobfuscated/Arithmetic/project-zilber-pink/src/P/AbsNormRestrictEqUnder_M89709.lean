import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.FixedFieldGaloisComm_M11268
import P.InertiaEqBotIffRamificationIdxEqOne_M90195
import P.FinitePrimesNormLe_M84776

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma restrict_scalars_mem_zpowers (σ : Gal(L/K)) (g : Gal(L/automorphism_fixed_field σ)) :
    g.restrictScalars K ∈ Subgroup.zpowers σ := by
  have h : g.restrictScalars K ∈ (automorphism_fixed_field σ).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact g.commutes ⟨y, hy⟩
  have h2 : (automorphism_fixed_field σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  rwa [h2] at h

private lemma smul_ideal_eq_restrict_scalars (σ : Gal(L/K)) (g : Gal(L/automorphism_fixed_field σ)) (Q : Ideal (𝓞 L)) :
    g • Q = (g.restrictScalars K) • Q := rfl

private lemma stabilizer_fixed_field_eq_top (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/automorphism_fixed_field σ) Q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [MulAction.mem_stabilizer_iff, smul_ideal_eq_restrict_scalars]
  have h := restrict_scalars_mem_zpowers σ g
  rw [← stabilizer_eq_zpowers_frobenius hI hσ] at h
  exact MulAction.mem_stabilizer_iff.mp h

private lemma inertia_fixed_field_eq_bot (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (hI : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/automorphism_fixed_field σ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    exact hg
  rw [hI, Subgroup.mem_bot] at h
  ext y
  exact congrArg (fun τ : Gal(L/K) => τ y) h

private lemma inertia_deg_eq_order (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 (automorphism_fixed_field σ)) = orderOf σ := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/automorphism_fixed_field σ))
    (Q.under (𝓞 (automorphism_fixed_field σ))) Q
  rw [stabilizer_fixed_field_eq_top σ Q hI hσ, inertia_fixed_field_eq_bot σ Q hI, Subgroup.card_top, Subgroup.card_bot,
    one_mul, card_galois_fixed_field_eq_order] at h
  exact h.symm

private lemma inertia_deg_under_eq_one (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 (automorphism_fixed_field σ))).inertiaDeg (𝓞 K) = 1 := by
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 (automorphism_fixed_field σ))) Q
  rw [inertia_deg_eq_order σ Q hI hσ, ← order_arith_frob hI hσ] at ht
  have hpos : 0 < orderOf σ := orderOf_pos σ
  exact (Nat.eq_of_mul_eq_mul_right hpos (ht.symm.trans (one_mul _).symm))

private lemma abs_norm_under_eq (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Ideal.absNorm (Q.under (𝓞 (automorphism_fixed_field σ))) = Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := Ideal.absNorm_pow_inertiaDeg ((Q.under (𝓞 (automorphism_fixed_field σ))).under (𝓞 K))
    (Q.under (𝓞 (automorphism_fixed_field σ)))
  rw [inertia_deg_under_eq_one σ Q hI hσ, pow_one, Ideal.under_under] at h
  exact h.symm

theorem abs_norm_restrict_eq_under {σ : Gal(L/K)} {x : ℝ} {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q ∈ frobenius_prime_set σ x) :
    Ideal.absNorm (restrict_height_one_prime (automorphism_fixed_field σ) Q).asIdeal = Ideal.absNorm (Q.asIdeal.under (𝓞 K)) := by
  have := Q.isMaximal
  exact abs_norm_under_eq σ Q.asIdeal hQ.1 hQ.2.1

theorem restrict_frobenius_prime_image (σ : Gal(L/K)) (x : ℝ) :
    Set.MapsTo (restrict_height_one_prime (automorphism_fixed_field σ)) (frobenius_prime_set σ x)
      {w | w ∈ frobenius_prime_set_1 (automorphism_over_fixed_field σ) ∧ (Ideal.absNorm w.asIdeal : ℝ) ≤ x} := by
  intro Q hQ
  have := Q.isMaximal
  have habs := abs_norm_restrict_eq_under hQ
  refine ⟨⟨Q.asIdeal, Q.isMaximal, rfl, inertia_fixed_field_eq_bot σ Q.asIdeal hQ.1, ?_⟩, ?_⟩
  · intro y
    have hc : Nat.card (𝓞 (automorphism_fixed_field σ) ⧸ Q.asIdeal.under (𝓞 (automorphism_fixed_field σ))) =
        Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
      rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        ← Ideal.absNorm_apply]
      exact habs
    have hy : (MulSemiringAction.toAlgHom (𝓞 (automorphism_fixed_field σ)) (𝓞 L) (automorphism_over_fixed_field σ)) y =
        (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) y := by
      apply RingOfIntegers.ext
      exact galois_action_apply σ (y : L)
    rw [hy, hc]
    exact hQ.2.1 y
  · rw [habs]
    exact hQ.2.2

theorem inj_on_restrict_fixed_field (σ : Gal(L/K)) (x : ℝ) :
    Set.InjOn (restrict_height_one_prime (automorphism_fixed_field σ)) (frobenius_prime_set σ x) := by
  intro Q₁ hQ₁ Q₂ _ h
  have := Q₁.isMaximal
  have hw : Q₁.asIdeal.under (𝓞 (automorphism_fixed_field σ)) = Q₂.asIdeal.under (𝓞 (automorphism_fixed_field σ)) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q₂.asIdeal.LiesOver (Q₁.asIdeal.under (𝓞 (automorphism_fixed_field σ))) := ⟨hw⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Q₁.asIdeal.under (𝓞 (automorphism_fixed_field σ))) Q₁.asIdeal Q₂.asIdeal Gal(L/automorphism_fixed_field σ)
  have hs : g ∈ MulAction.stabilizer Gal(L/automorphism_fixed_field σ) Q₁.asIdeal := by
    rw [stabilizer_fixed_field_eq_top σ Q₁.asIdeal hQ₁.1 hQ₁.2.1]
    exact Subgroup.mem_top g
  rw [MulAction.mem_stabilizer_iff.mp hs] at hg
  exact HeightOneSpectrum.ext hg

end

end is_admissible_shift
end Deduction_1
