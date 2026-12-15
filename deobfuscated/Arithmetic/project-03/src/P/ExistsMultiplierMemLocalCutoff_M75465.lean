module
public import P.PolynomialBoundCondition_M10082

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m : ℕ)

private lemma exists_multiplier_mem_local_cutoff {t : K} (ht : t ∈ local_sq_error_cutoff_estimate B y m) :
    ∃ u ∈ M, u • t ∈ local_sq_error_cutoff_estimate A y m := by
  let P : Submodule B K :=
    { carrier := {t | ∃ u ∈ M, u • t ∈ local_sq_error_cutoff_estimate A y m}
      add_mem' := by
        rintro a b ⟨u, hu, ha⟩ ⟨v, wed_100, hb⟩
        refine ⟨v * u, M.mul_mem wed_100 hu, ?_⟩
        rw [smul_add, mul_smul, mul_comm, mul_smul]
        exact add_mem (Submodule.smul_mem _ v ha) (Submodule.smul_mem _ u hb)
      zero_mem' := ⟨1, M.one_mem, by simp⟩
      smul_mem' := by
        rintro b a ⟨u, hu, ha⟩
        obtain ⟨⟨c, v⟩, hc⟩ := IsLocalization.surj M b
        have hc' : algebraMap B K b * algebraMap A K v = algebraMap A K c := by
          rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K c,
            ← map_mul, hc]
        refine ⟨v * u, M.mul_mem v.2 hu, ?_⟩
        have h : ((v : A) * u) • b • a = c • u • a := by
          simp only [Algebra.smul_def, map_mul]
          linear_combination (algebraMap A K u * a) * hc'
        rw [h]
        exact Submodule.smul_mem _ c ha }
  have hle : local_sq_error_cutoff_estimate B y m ≤ P := by
    rw [local_sq_error_cutoff_estimate, Submodule.span_pow, Submodule.span_le]
    intro x hx
    refine ⟨1, M.one_mem, ?_⟩
    rw [one_smul, local_sq_error_cutoff_estimate, Submodule.span_pow]
    exact Submodule.subset_span hx
  exact hle ht

private lemma exists_common_scalar_for_finset (s : Finset (local_sq_error_cutoff_estimate B y m)) :
    ∃ u ∈ M, ∀ t ∈ s, u • (t : K) ∈ local_sq_error_cutoff_estimate A y m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, by simp⟩
  | insert t s _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨v, wed_100, ht⟩ := exists_multiplier_mem_local_cutoff M y m t.2
    refine ⟨v * u, M.mul_mem wed_100 hu, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ u ht
    · rw [mul_smul]
      exact Submodule.smul_mem _ v (h x hx)

theorem linear_independence_submodule_condition_1 : rank_le_of_finrank_eq_base_change := by
  intro A B K ι _ _ _ _ _ _ _ _ M _ y m r hA _ hr
  subst hr
  have := hA.isDomain (algebraMap A K)
  have := (algebraMap B K).domain_nontrivial
  have : Module.Finite A (local_sq_error_cutoff_estimate A y m) := Module.Finite.iff_fg.2 (fg_local_cutoff_ideal y m)
  refine rank_le fun s hs => ?_
  obtain ⟨u, hu, hs'⟩ := exists_common_scalar_for_finset M y m s
  have hu0 : (u : A) ≠ 0 := by
    rintro rfl
    simpa using IsLocalization.map_units B (⟨0, hu⟩ : M)
  let f : s → local_sq_error_cutoff_estimate A y m := fun t => ⟨u • ((t : local_sq_error_cutoff_estimate B y m) : K), hs' t t.2⟩
  have hf : LinearIndependent A f := by
    refine linearIndependent_iff'.2 fun t g hsum i hi => ?_
    have hsum' : ∑ j ∈ t, algebraMap A B (g j * u) • (j : local_sq_error_cutoff_estimate B y m) = 0 := by
      have h := congrArg (fun z : local_sq_error_cutoff_estimate A y m => (z : K)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, f, Submodule.coe_zero] at h
      apply Subtype.ext
      simpa [Submodule.coe_sum, algebraMap_smul, mul_smul] using h
    have h := congrArg (algebraMap B K) (linearIndependent_iff'.1 hs t _ hsum' i hi)
    rw [← IsScalarTower.algebraMap_apply, map_zero, map_eq_zero_iff _ hA] at h
    exact (mul_eq_zero.1 h).resolve_right hu0
  simpa using hf.fintype_card_le_finrank

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
