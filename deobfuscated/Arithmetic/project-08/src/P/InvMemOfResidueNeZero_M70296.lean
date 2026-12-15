import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_property_of_dedekind_domain

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem inv_mem_of_residue_ne_zero {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem mem_valuation_subring_of_mem_adjoin {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem valuation_simultaneous_approximation (h_iff_29 : dedekind_global_condition_1) (hPa : ParameterFamilyControl) (D : Subalgebra F K) (hD : AffineDedekindModel D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.is_dedekind_domain
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (h_iff_29 K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end field_property_of_dedekind_domain

theorem field_property_of_dedekind_domain : field_isomorphism_condition := by
  classical
  intro h_arg_685 hPl h_iff_29 hPa hCA M Γ Q A ψ hA hψ
  have h_loc_12620 : sharp_mordell_conjecture M.F M.K := M.function.1
  have h_inj_64 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have h_ne_zero_999 : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := h_arg_685 M.F M.K h_loc_12620 ψ⁻¹ h_inj_64
  have hfin := (hPl M.F M.K h_loc_12620).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.exists_chart_for_parameter_fiber
    obtain ⟨hD, -, h_loc_19796⟩ := hCA M ch hch
    have h_loc_13710 : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, h_loc_4093, hf⟩ := field_property_of_dedekind_domain.valuation_simultaneous_approximation h_iff_29 hPa _ hD h_loc_13710.toFinset (fun _ => b) ψ h_ne_zero_999
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact field_property_of_dedekind_domain.mem_valuation_subring_of_mem_adjoin P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (field_property_of_dedekind_domain.inv_mem_of_residue_ne_zero hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact field_property_of_dedekind_domain.inv_mem_of_residue_ne_zero hP.2.2)
    obtain ⟨a', ha', period_pairing_add_left_1⟩ := (h_loc_19796 f).1 h_loc_4093
    refine ⟨a', ha', a' • f, hle period_pairing_add_left_1, fun P hP h_loc_6647 h_loc_13337 => ?_⟩
    have h_loc_14536 : P ∈ h_loc_13710.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, h_loc_6647, h_loc_13337⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P h_loc_14536)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, h_loc_16184, hb⟩ := field_property_of_dedekind_domain.valuation_simultaneous_approximation h_iff_29 hPa _ hcov.1 hfin.toFinset ap ψ h_ne_zero_999
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (field_property_of_dedekind_domain.inv_mem_of_residue_ne_zero hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with h_loc_6647
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (h_loc_6647 hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact field_property_of_dedekind_domain.inv_mem_of_residue_ne_zero hP.2)
    refine ⟨b, h_loc_16184, fun P hP h_loc_6647 h_loc_13337 => ?_, fun P hP h_loc_6647 h_loc_13337 => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, h_loc_13337⟩)
      simpa [ap, h_loc_6647] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, h_loc_13337⟩)
      simpa [ap, h_loc_6647] using h

end w_arith.SmoothCurve_1
