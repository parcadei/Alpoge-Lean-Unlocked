import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

namespace ideal_norm_condition_3

open NumberField Height

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

noncomputable abbrev rational_functions_take_values_comp_spec (i : L →+* ℂ) : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange

theorem exists_preimage_of_relation_mem (i : L →+* ℂ) (x : L) : i x ∈ rational_functions_take_values_comp_spec i := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩

instance (i : L →+* ℂ) : FiniteDimensional ℚ (rational_functions_take_values_comp_spec i) :=
  Module.Finite.of_surjective
    ({ toFun := fun x => ⟨i x, exists_preimage_of_relation_mem i x⟩
       map_add' := fun x y => Subtype.ext (map_add i x y)
       map_smul' := fun c x => Subtype.ext (map_rat_smul i c x) } : L →ₗ[ℚ] rational_functions_take_values_comp_spec i)
    fun z => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨x, Subtype.ext hx⟩

noncomputable abbrev embedded_intermediate_field (i : L →+* ℂ) (i' : L' →+* ℂ) : IntermediateField ℚ ℂ := rational_functions_take_values_comp_spec i ⊔ rational_functions_take_values_comp_spec i'

instance (i : L →+* ℂ) (i' : L' →+* ℂ) : NumberField (embedded_intermediate_field i i') := {}

noncomputable def left (i : L →+* ℂ) (i' : L' →+* ℂ) : L →+* embedded_intermediate_field i i' :=
  i.codRestrict (embedded_intermediate_field i i') fun x => le_sup_left (a := rational_functions_take_values_comp_spec i) (b := rational_functions_take_values_comp_spec i') (exists_preimage_of_relation_mem i x)

noncomputable def right (i : L →+* ℂ) (i' : L' →+* ℂ) : L' →+* embedded_intermediate_field i i' :=
  i'.codRestrict (embedded_intermediate_field i i') fun x => le_sup_right (a := rational_functions_take_values_comp_spec i) (b := rational_functions_take_values_comp_spec i') (exists_preimage_of_relation_mem i' x)

theorem exists_nonzero_smul_of_common_image {ι : Type} (i : L →+* ℂ) (i' : L' →+* ℂ) {v : ι → ℂ} {y : ι → L} {y' : ι → L'}
    (h : is_etale_polynomial_presentation i y v) (h' : is_etale_polynomial_presentation i' y' v) :
    ∃ μ : embedded_intermediate_field i i', μ ≠ 0 ∧ (fun j => right i i' (y' j)) = μ • fun j => left i i' (y j) := by
  obtain ⟨κ, hκ, rfl⟩ := h
  obtain ⟨κ', hκ', e⟩ := h'
  have key : ∀ j, κ * i (y j) = κ' * i' (y' j) := fun j => congrFun e j
  by_cases hy : ∀ j, y j = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    funext j
    have d : i' (y' j) = 0 := by
      have := key j
      rw [hy j, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ'
    rw [(map_eq_zero i').1 d, hy j, map_zero, map_zero]
  · simp only [not_forall] at hy
    obtain ⟨j₀, degree_budget⟩ := hy
    have h₀ : i (y j₀) ≠ 0 := (map_ne_zero i).2 degree_budget
    have h₀' : y' j₀ ≠ 0 := by
      intro d
      have := key j₀
      rw [d, map_zero, mul_zero] at this
      exact mul_ne_zero hκ h₀ this
    refine ⟨right i i' (y' j₀) / left i i' (y j₀), div_ne_zero ((map_ne_zero _).2 h₀') ((map_ne_zero _).2 degree_budget),
      funext fun j => Subtype.ext ?_⟩
    show i' (y' j) = i' (y' j₀) / i (y j₀) * i (y j)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    refine mul_left_cancel₀ hκ' ?_
    linear_combination (-(i (y j₀))) * key j + i (y j) * key j₀

end ideal_norm_condition_3

theorem number_field_intermediate_field : ideal_norm_condition_3 := by
  intro ι L L' _ _ _ _ _ i i' v y y' h h'
  obtain ⟨μ, hμ, e⟩ := ideal_norm_condition_3.exists_nonzero_smul_of_common_image i i' h h'
  rw [← ind_102.HeightAxioms.normalized_log_height_map_1 (ideal_norm_condition_3.left i i') y, ← ind_102.HeightAxioms.normalized_log_height_map_1 (ideal_norm_condition_3.right i i') y', e,
    Height.logHeight_smul_eq_logHeight _ hμ]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
