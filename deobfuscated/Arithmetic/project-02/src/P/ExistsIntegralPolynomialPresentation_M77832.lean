module
public import P.FiniteTypeFieldCondition_M09392

@[expose] public section

noncomputable section

namespace Corollaries_1.GeneratedCotangent_1

open MvPolynomial

theorem exists_integral_polynomial_presentation {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {ρ : K}
    (hρ : ¬ IsIntegral A ρ) :
    ∃ (s : ℕ) (T : Fin s → K) (q : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K))
      (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
      IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T ∧ Prime q ∧ 1 < v ρ ∧
      v (aeval T q) < 1 ∧
      (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K),
        ¬ q ∣ b ∧ x * aeval T b = aeval T a) ∧
      (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
      (∀ b ∈ B, v b ≤ 1) ∧ (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) ∧
      ∀ a ∈ A, a ∈ B := by
  classical
  obtain ⟨S, hS⟩ := hA
  set κ : IntermediateField ℚ K := ⊥
  have h_le_13 : A ≤ (Algebra.adjoin κ (S : Set K)).restrictScalars ℚ := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hx)
  have htop : IntermediateField.adjoin κ (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨p, hp, r, hr, rfl⟩ := hK x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (h_le_13 hp))
      (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (h_le_13 hr))
  have hfg : (⊤ : IntermediateField κ K).FG := ⟨S, htop⟩
  let h_loc_23434 : Subalgebra κ K :=
    { carrier := A
      mul_mem' := A.mul_mem
      add_mem' := A.add_mem
      algebraMap_mem' := fun r => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp r.2
        change (r : K) ∈ A
        rw [← hc]
        exact A.algebraMap_mem c }
  have h_mem_2343 : h_loc_23434.FG := by
    refine ⟨S, le_antisymm ?_ fun x hx => h_le_13 hx⟩
    rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ A
    rw [← hS]
    exact Algebra.subset_adjoin hx
  have h_loc_10164 : ¬ IsIntegral h_loc_23434 ρ := fun h =>
    hρ (w_arith.V.FieldExtensionData.is_integral_of_subalgebra_inclusion_2 (fun x hx => hx) h)
  obtain ⟨s, T, hT, h_le_675, h_le_2761⟩ := w_arith.V.FieldExtensionData.integral_extension_condition_iterate_jump K κ hfg h_loc_23434 h_mem_2343 ρ h_loc_10164
  obtain ⟨q, v, R, B, e, hq, h_lt_581, h_le_85, hR, hB, hBe, h_loc_21411, hunit⟩ :=
    w_arith.V.FieldExtensionData.absolute_value_valuation_condition_holds_3 K κ hfg s T hT ρ h_le_2761
  refine ⟨s, T, q, v, R, B, e, hT, hq, h_lt_581, h_le_85, hR, hB, hBe, h_loc_21411, hunit, fun a ha => ?_⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    refine (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [map_one, mul_one]
    rfl
  exact (hB a).mpr (w_arith.V.FieldExtensionData.is_integral_of_subalgebra_inclusion_2 hsub (h_le_675 a ha))

end Corollaries_1.GeneratedCotangent_1
