import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.SumExEqIteDvd_M71685
import P.AdditionFormulaDerivatives_M73838
import P.PrimesOverOfStabilizerLe_M34746
import P.DegreeBoundOfSplitPrimes_M61159
import P.FiniteHeightOneIdeals_M54677
import P.InertiaEqBotIffRamificationIdxEqOne_M90195

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_character_nontrivial (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {ψ : Gal(L/K) →* ℂˣ} (hψ : ψ ≠ 1) : ¬ (ideal_character_of_galois_character hr ψ).ideal_character_condition := by
  classical
  intro hP
  set N : Subgroup Gal(L/K) := ψ.ker with hN
  set M : IntermediateField K L := IntermediateField.fixedField N with hM
  have hfix : M.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  have hspec := (hr K L ψ).choose_spec.1
  set S : Finset (HeightOneSpectrum (𝓞 K)) := (finite_height_one_ideals (K := K) (L := L)).toFinset with hS
  have hsplit : ∀ v ∈ ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ),
      (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal := by
    intro v wed_100
    have hv' : v ∉ distinguished_finite_places K L := fun h => wed_100 (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr h))
    obtain ⟨Q, h_monic_31, h_loc_18077, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
        Q.inertia Gal(L/K) = ⊥ := by
      by_contra hcon
      apply hv'
      show ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥
      intro Q h_monic_31 h_loc_18077 hI
      exact hcon ⟨Q, h_monic_31, h_loc_18077, hI⟩
    have := h_monic_31
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have hc := hspec Q σ hσ
    have szp_100 : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 := by
      intro g hg
      rw [hI] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_of_eq_true _ _ (eq_true szp_100), h_loc_18077] at hc
    have eva_108 : (ideal_character_of_galois_character hr ψ).toFun v.asIdeal ≠ 0 := by
      change (hr K L ψ).choose.toFun v.asIdeal ≠ 0
      rw [hc]
      exact Units.ne_zero _
    have hcop : IsCoprime v.asIdeal (ideal_character_of_galois_character hr ψ).modulus := by
      by_contra h
      exact eva_108 (((ideal_character_of_galois_character hr ψ).eq_zero_iff v.asIdeal v.ne_bot).mpr h)
    have h1 := hP v.asIdeal v.ne_bot hcop
    have h_mem_331 : σ ∈ N := by
      rw [hN, MonoidHom.mem_ker]
      apply Units.ext
      change ((ψ σ : ℂˣ) : ℂ) = 1
      rw [← hc]
      exact h1
    have hD : MulAction.stabilizer Gal(L/K) Q ≤ M.fixingSubgroup := by
      rw [stabilizer_eq_zpowers_frobenius hI hσ, hfix]
      exact (Subgroup.zpowers_le).mpr h_mem_331
    exact primes_over_of_stabilizer_le hab M Q v.asIdeal h_loc_18077 hD
  have exists_weighted_homogeneous_monic_relation : Module.finrank K M = 1 := by
    apply dedekind_degree_sub_bad_primes K M S
    intro n
    have hsum := degree_bound_of_split_primes K M ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) hsplit n
    refine le_trans (le_of_eq ?_) hsum
    congr 1
    set f : HeightOneSpectrum (𝓞 K) → ℝ := fun v => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 with hf
    have hfin : (Function.support f).Finite := by
      refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
        (fun a _ b _ h => HeightOneSpectrum.ext h)).subset ?_
      intro v wed_100
      rw [Function.mem_support] at wed_100
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
      show Ideal.absNorm v.asIdeal ≤ n
      split_ifs at hk' with h
      · by_cases h0 : Ideal.absNorm v.asIdeal = 0
        · exact absurd (by rw [h0]; simp) hk'
        · rw [← h]
          have val_151 := (Finset.mem_Icc.mp hk).1
          exact le_self_pow (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
      · exact absurd rfl hk'
    show (∑ᶠ v, f v) - ∑ v ∈ S, f v = ∑ᶠ v ∈ (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ, f v
    rw [← finsum_mem_univ, ← finsum_mem_inter_add_sdiff' (t := (S : Set (HeightOneSpectrum (𝓞 K))))
      (by simpa using hfin), Set.univ_inter, finsum_mem_coe_finset, ← Set.compl_eq_univ_sdiff]
    ring
  have hbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp exists_weighted_homogeneous_monic_relation
  have htop : N = ⊤ := by rw [← hfix, hbot, IntermediateField.fixingSubgroup_bot]
  apply hψ
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.one_apply]
  have hg : g ∈ N := htop ▸ Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg

end

end is_admissible_shift
end Deduction_1
