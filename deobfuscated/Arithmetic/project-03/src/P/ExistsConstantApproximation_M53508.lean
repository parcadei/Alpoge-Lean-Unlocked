module
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem exists_constant_approximation {x : F} (hx : valuation_tuple_condition k x) (D : Isr_100 k F) {α : PadicComplexValuation k F → F}
    (hα : α ∈ valuation_algebra_map k F)
    (h0 : ∀ h ∈ galois_double_theta_translate (relative_derivation_at k x - D), ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ period_map_absolute_value_bound D := by
  classical
  obtain ⟨ω, hω, hres⟩ := functional_eq_finsum_residues hx
  set W := relative_derivation_at k x
  by_contra eva_108
  let α' : valuation_algebra_map k F := ⟨α, hα⟩
  have hα' : α' ∉ derivation_submodule D := fun h => eva_108 (mem_iff_sub_const_bounded.1 h)
  obtain ⟨η, hη, is_unit_of_matrix_base_change⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have h_loc_7175 : η ∈ (derivation_submodule D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [is_unit_of_matrix_base_change, Submodule.mem_bot] at this
  let ω' : Module.Dual k (valuation_algebra_map k F) := ω ∘ₗ (valuation_algebra_map k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (derivation_submodule E).dualAnnihilator ↔ E ≤ W := fun E => exists_vanishing_differential.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (PadicComplexValuation k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + field_range_le_of_ratios_generate P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := exists_scalar_of_mem_annihilator ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (relative_derivation_bound_mono (inf_le_left (a := D))) _)) h_loc_7175) n
  have h_le_4646 : f ∈ galois_double_theta_translate (W - D) := by
    rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
    · exact zero_mem _
    have := coordinate_mem_dual_annihilator (hf ▸ h_loc_7175) ((mem_divisor_space_iff_1 (D := exists_monic_division_degree_bound k f) (inv_ne_zero pair_eq_code_of_equality)).2 (by
      rw [← deriv_mul_eventually (inv_ne_zero pair_eq_code_of_equality) pair_eq_code_of_equality, inv_mul_cancel₀ pair_eq_code_of_equality, degree_eq_zero_iff_constant.2 ⟨1, map_one _⟩]))
    rw [show coordinate_relation_splitting (coordinate_relation_splitting ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [coordinate_relation_eq_smul, pair_eq_code_of_equality], m] at this
    rw [mem_divisor_space_iff_1 pair_eq_code_of_equality, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, coordinate_relation_eq_smul]
  change ω (f • α) = 0
  rw [hres _ ((valuation_algebra_map k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f h_le_4646

end IntermediateFieldArithmetic
