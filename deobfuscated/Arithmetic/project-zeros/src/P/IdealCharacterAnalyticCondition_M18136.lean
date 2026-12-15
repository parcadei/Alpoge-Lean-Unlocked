import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.CharacterExtensionCondition_M60344
import P.SumExEqIteDvd_M71685
import P.IdealCharacterOfGaloisApply_M67685
import P.IdealCharacterNontrivial_M08902
import P.ZetaEqProdIdealCharacters_M90985
import P.ExistsScalarMultipleOfEvaluation_M48102

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem ideal_character_analytic_condition {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : dirichlet_series_condition_1)
    (hhk : ideal_character_series_continuation) (ψ : Gal(L/K) →* ℂˣ) : character_extension_condition (is_admissible_shift.ideal_character_of_galois_character hr ψ) L := by
  classical
  have bounded_field_representation_one : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (is_admissible_shift.ideal_character_of_galois_character hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (is_admissible_shift.ideal_character_of_galois_character hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(is_admissible_shift.ideal_character_of_galois_character hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact is_admissible_shift.ideal_character_of_galois_apply (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have h_loc_9481 : (is_admissible_shift.ideal_character_of_galois_character hr (1 : Gal(L/K) →* ℂˣ)).ideal_character_condition :=
    fun I hI _ => bounded_field_representation_one I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (is_admissible_shift.ideal_character_of_galois_character hr χ).ideal_character_condition ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra eva_108
      exact is_admissible_shift.ideal_character_nontrivial hr hab eva_108 h
    · rintro rfl
      exact h_loc_9481
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L := by
    intro χ
    simp [is_admissible_shift.sum_ex_eq_ite_dvd_1]
  choose F h_diff_80 hF using fun χ : Gal(L/K) →* ℂˣ => exists_scalar_multiple_of_evaluation hhk (is_admissible_shift.ideal_character_of_galois_character hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (is_admissible_shift.sum_ex_eq_ite_dvd_1 K L).erase ψ, F χ s, h_diff_80 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => h_diff_80 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (is_admissible_shift.sum_ex_eq_ite_dvd_1 K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← is_admissible_shift.zeta_eq_prod_ideal_characters hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (is_admissible_shift.sum_ex_eq_ite_dvd_1 K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end Deduction_1.IdealSeries
