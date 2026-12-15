module

public import P.ExistsInertiaLift_M42707
public import P.FrobeniusCongruentIffMemInertia_M67636

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem ideal_galois_fiber_card_eq [IsGalois K L] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) {y y' : Ideal (𝓞 L) × Gal(L/K)}
    (hy : y ∈ ideal_galois_pairs (L := L) v j) (hy' : y' ∈ ideal_galois_pairs (L := L) v j) (h1 : y.1 = y'.1) :
    (galois_prime_fiber M v j y).ncard = (galois_prime_fiber M v j y').ncard := by
  classical
  obtain ⟨hP, -, h_loc_15897⟩ := hy
  obtain ⟨-, -, h_arg_463⟩ := hy'
  set i : Gal(L/K) := y.2⁻¹ * y'.2 with h_arg_5323
  have hi : i ∈ y.1.inertia Gal(L/K) := by
    haveI := hP
    exact (frobenius_congruent_iff_mem_inertia h_loc_15897).1 (by rw [h1]; exact h_arg_463)
  let ℓ : Ideal (𝓞 M) → Gal(M/K) := fun Q =>
    if hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 then
      haveI := hQ.1
      Classical.choose (exists_inertia_lift Q i (by rw [hQ.2]; exact hi))
    else 1
  have hℓ : ∀ Q : Ideal (𝓞 M), Q.IsPrime → Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 →
      ℓ Q ∈ Q.inertia Gal(M/K) ∧ exists_residue_specialization L (ℓ Q) = i := by
    intro Q hQp one_sub_commutes_ad
    have hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := ⟨hQp, one_sub_commutes_ad⟩
    simp only [ℓ, dif_pos hQ]
    haveI := hQp
    exact Classical.choose_spec (exists_inertia_lift Q i (by rw [hQ.2]; exact hi))
  apply Set.ncard_congr (fun x _ => (x.1, x.2 * ℓ x.1))
  · rintro ⟨Q, g⟩ ⟨⟨hQp, h_loc_18077, hg⟩, hres⟩
    have one_sub_commutes_ad : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := congrArg Prod.fst hres
    have hgr : exists_residue_specialization L g = y.2 := congrArg Prod.snd hres
    obtain ⟨combine_arithmetic_bounds, hri⟩ := hℓ Q hQp one_sub_commutes_ad
    haveI := hQp
    refine ⟨⟨hQp, h_loc_18077, ?_⟩, ?_⟩
    · exact (frobenius_congruent_iff_mem_inertia hg).2 (by rwa [inv_mul_cancel_left])
    · refine Prod.ext ?_ ?_
      · exact one_sub_commutes_ad.trans h1
      · change exists_residue_specialization L (g * ℓ Q) = y'.2
        rw [map_mul, hgr, hri, h_arg_5323, mul_inv_cancel_left]
  · rintro ⟨Q, g⟩ ⟨Q', g'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_right_cancel h2
  · rintro ⟨Q, g'⟩ ⟨⟨hQp, h_loc_18077, hg'⟩, hres⟩
    have one_sub_commutes_ad : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := (congrArg Prod.fst hres).trans h1.symm
    have hgr : exists_residue_specialization L g' = y'.2 := congrArg Prod.snd hres
    obtain ⟨combine_arithmetic_bounds, hri⟩ := hℓ Q hQp one_sub_commutes_ad
    haveI := hQp
    refine ⟨(Q, g' * (ℓ Q)⁻¹), ⟨⟨hQp, h_loc_18077, ?_⟩, ?_⟩, ?_⟩
    · exact (frobenius_congruent_iff_mem_inertia hg').2 (by rw [inv_mul_cancel_left]; exact inv_mem combine_arithmetic_bounds)
    · refine Prod.ext ?_ ?_
      · exact one_sub_commutes_ad
      · change exists_residue_specialization L (g' * (ℓ Q)⁻¹) = y.2
        rw [map_mul, map_inv, hgr, hri, h_arg_5323]
        group
    · change (Q, g' * (ℓ Q)⁻¹ * ℓ Q) = (Q, g')
      rw [inv_mul_cancel_right]

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4
