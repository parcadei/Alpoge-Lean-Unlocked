import P.NumberFieldHeightBoundCondition_M45419

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace FiniteIdealGenerators

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem is_noetherian_parameter_chart (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.exists_chart_for_parameter_fiber b) := by
  classical
  refine isNoetherianRing_of_fg ⟨(Set.finite_range fun i => Y.x i / Y.x b).toFinset, ?_⟩
  simp [ProjectiveImageCriterion.exists_chart_for_parameter_fiber]

theorem exists_chart_ratio_witness (Y : ProjectiveImageCriterion k K) (J : ∀ b, Ideal (Y.exists_chart_for_parameter_fiber b)) {b c : Fin (Y.M + 1)}
    {s : Y.exists_chart_for_parameter_fiber b} {e E : ℕ} (he : e ≤ E) {s' : Y.exists_chart_for_parameter_fiber c} (hs' : s' ∈ J c)
    (com_102 : (s' : K) = s * (Y.x b / Y.x c) ^ e) :
    ∃ y : Y.exists_chart_for_parameter_fiber c, y ∈ J c ∧ (y : K) = s * Y.x b ^ E / Y.x c ^ E := by
  let u : Y.exists_chart_for_parameter_fiber c := ⟨Y.x b / Y.x c, Algebra.subset_adjoin ⟨b, rfl⟩⟩
  refine ⟨s' * u ^ (E - e), Ideal.mul_mem_right _ _ hs', ?_⟩
  have hu : (u : K) = Y.x b / Y.x c := rfl
  rw [mul_div_assoc, ← div_pow]
  push_cast
  rw [com_102, hu, mul_assoc, ← pow_add, Nat.add_sub_cancel' he]

end FiniteIdealGenerators

open FiniteIdealGenerators in
theorem ideal_field_criterion : bombieri_lang_conjecture_9 := by
  intro k K _ _ _ Y J blo_104
  classical
  have hfg : ∀ b, (J b).FG := fun b =>
    haveI := is_noetherian_parameter_chart Y b
    IsNoetherian.noetherian (J b)
  choose S hS using hfg
  let ι := Σ b : Fin (Y.M + 1), (S b : Set (Y.exists_chart_for_parameter_fiber b))
  have hmem : ∀ i : ι, (i.2 : Y.exists_chart_for_parameter_fiber i.1) ∈ J i.1 := fun i => hS i.1 ▸ Ideal.subset_span i.2.2
  choose e a' ha' com_102 using fun (i : ι) c => blo_104 i.1 c i.2 (hmem i)
  let E := Finset.univ.sup fun p : ι × Fin (Y.M + 1) => e p.1 p.2
  have he : ∀ i c, e i c ≤ E := fun i c =>
    Finset.le_sup (f := fun p : ι × Fin (Y.M + 1) => e p.1 p.2) (Finset.mem_univ (i, c))
  let G : ι → K := fun i => ((i.2 : Y.exists_chart_for_parameter_fiber i.1) : K) * Y.x i.1 ^ E
  choose y hy hyv using fun (i : ι) c => exists_chart_ratio_witness Y J (he i c) (ha' i c) (com_102 i c)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, E, fun l => G (eqv.symm l), fun c l => y (eqv.symm l) c,
    fun c => ⟨fun l => hyv _ _, le_antisymm ?_ ?_⟩⟩
  · rw [← hS c, Ideal.span_le]
    intro s hs
    have homogeneous_component_eq_self_1 : y ⟨c, ⟨s, hs⟩⟩ c = s := Subtype.ext <| by
      rw [hyv]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Y.x_ne c))
    refine Ideal.subset_span ⟨eqv ⟨c, ⟨s, hs⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact homogeneous_component_eq_self_1
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hy _ _

end w_arith.Hyperbolic_1
