module
public import P.MonomialFamilySpan_M23857
public import P.ValuationGeneratorLeOne_M63543

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace relative_valuation_condition

variable {Ω : Type} [Field Ω] [Algebra base_field Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def bounded_adjoin_representation (ω : Ω[Ω⁄base_field]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D base_field Ω (U i)

variable {w U}

theorem bounded_adjoin_zero : bounded_adjoin_representation w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem bounded_adjoin_representation.add {ω ω' : Ω[Ω⁄base_field]} (h : bounded_adjoin_representation w U ω) (h' : bounded_adjoin_representation w U ω') : bounded_adjoin_representation w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem bounded_adjoin_representation.smul {ω : Ω[Ω⁄base_field]} (h : bounded_adjoin_representation w U ω) {c : Ω} (hc : w c ≤ 1) : bounded_adjoin_representation w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem bounded_adjoin_representation.exi_106 {ω : Ω[Ω⁄base_field]} (h : bounded_adjoin_representation w U ω) : bounded_adjoin_representation w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem bounded_adjoin_sum {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄base_field]} (h : ∀ i ∈ s, bounded_adjoin_representation w U (ω i)) :
    bounded_adjoin_representation w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem derivation_mem_bounded_adjoin (i : Fin n) : bounded_adjoin_representation w U (D base_field Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def valuation_subring_as_subring : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ bounded_adjoin_representation w U (D base_field Ω f)}
  zero_mem' := ⟨by simp, by simpa using bounded_adjoin_zero⟩
  one_mem' := ⟨by simp, by simpa using bounded_adjoin_zero⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.exi_106⟩

theorem mem_of_mul_mem_residue_ne_zero {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ valuation_subring_as_subring w U) (hb1 : w b = 1)
    (hfb : f * b ∈ valuation_subring_as_subring w U) : f ∈ valuation_subring_as_subring w U := by
  refine ⟨hf, ?_⟩
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D base_field Ω f = b⁻¹ • (D base_field Ω (f * b) - f • D base_field Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).exi_106).smul (by rw [map_inv₀, hb1, inv_one])

theorem tensor_map_of_pure_tensor_formula {F : Type} [Field F] [Algebra base_field F] {g : ℕ} (a : F →ₐ[base_field] Ω) {T : Fin g → F}
    (hT : IntegralDifferentialBasis (map_of_equiv_add_smul w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ valuation_subring_as_subring w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower base_field F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have is_unit_of_matrix_base_change := congrArg (KaehlerDifferential.map base_field base_field F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at is_unit_of_matrix_base_change
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at is_unit_of_matrix_base_change
  rw [is_unit_of_matrix_base_change]
  refine bounded_adjoin_sum _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (derivation_mem_bounded_adjoin (e i)).smul (hc i)

theorem logarithmic_scale_bounds_1 (hA : intermediate_field_norm_condition_2) (hB : intermediate_field_norm_bound) : ring_condition_11 := by
  intro facts _ h_loc_5469 _ h_arg_5570
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' height_bound_prod h_loc_5752 hT hT'
  constructor
  · intro hme_109
    have h_loc_19293 := (h_arg_5570 F E Ω a b s w hw g height_bound_prod ⟨T, hT⟩ hme_109).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ valuation_subring_as_subring w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact tensor_map_of_pure_tensor_formula a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact tensor_map_of_pure_tensor_formula b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' height_bound_prod hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, h_le_1699, hfb⟩ := h_loc_19293 f (Set.mem_univ f) hf
      exact (mem_of_mul_mem_residue_ne_zero hf (hsub hβ) h_le_1699 (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.dual_valuation_property_1 Ω s w (g + g') _ h_loc_5752 hframe
    exact h_loc_5469 F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end relative_valuation_condition

public theorem valuation_ring_property_1 : ring_condition_11 := relative_valuation_condition.logarithmic_scale_bounds_1 relative_valuation_condition.integral_extension_property_1 relative_valuation_finiteness

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
