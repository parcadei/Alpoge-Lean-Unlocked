module
public import P.FiniteResidueSupport_M54717

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

private theorem residue_zero_2 {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) :
    exists_surjective_residue_map_1 k x P 0 = 0 :=
  residue_eq_zero_of_derivative_bound hx P (by simp)

private theorem residue_eq_zero_of_divisor_le {x : F} (hx : valuation_tuple_condition k x) {D : Isr_100 k F}
    {α : PadicComplexValuation k F → F} (hα : α ∈ period_map_absolute_value_bound D) {P : PadicComplexValuation k F} (hP : D P ≤ relative_derivation_at k x P) :
    exists_surjective_residue_map_1 k x P (α P) = 0 := by
  refine residue_eq_zero_of_derivative_bound hx P ?_
  rw [map_mul]
  rcases eq_or_ne (rat_func_derivation k P.u x) 0 with hd | hd
  · simp [hd]
  have h_loc_11950 : order_at_place k x P = P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u x) := rfl
  rw [valuation_expansion_eq hx P, h_loc_11950] at hP
  calc P.1 (α P) * P.1 (rat_func_derivation k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u x)) := by
        rw [← P.valuation_eq_exp_neg_valuation_exponent hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem finite_support_residue {x : F} (hx : valuation_tuple_condition k x) {α : PadicComplexValuation k F → F}
    (hα : α ∈ valuation_algebra_map k F) : (Function.support fun P => exists_surjective_residue_map_1 k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - relative_derivation_at k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (residue_eq_zero_of_divisor_le hx hD (by omega))

private def residue_map_sum_relation {x : F} (hx : valuation_tuple_condition k x) : (valuation_algebra_map k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, residue_factorization_add hx]
    exact finsum_add_distrib (finite_support_residue hx α.2) (finite_support_residue hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, residue_map_mul_constant hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem functional_eq_finsum_residues {x : F} (hx : valuation_tuple_condition k x) :
    ∃ ω : (PadicComplexValuation k F → F) →ₗ[k] k, DerivationAnnihilator ω (relative_derivation_at k x) ∧
      ∀ α ∈ valuation_algebra_map k F, ω α = ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (valuation_algebra_map k F).restrictScalars k) (residue_map_sum_relation hx)
  have e' : ∀ α ∈ valuation_algebra_map k F, ω α = ∑ᶠ P : PadicComplexValuation k F, exists_surjective_residue_map_1 k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (constant_mem_valuation_algebra f)).trans (compositum_valuation_compatibility hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : rat_func_derivation k P.u x ≠ 0 := (parameter_iff_derivation_ne_zero (padic_complex_valuation_bound P)).1 hx
    have h_loc_11950 : order_at_place k x P = P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u x) := rfl
    rw [valuation_expansion_eq hx P, h_loc_11950] at hP
    have hα : Pi.single P (P.u⁻¹ * (rat_func_derivation k P.u x)⁻¹) ∈ period_map_absolute_value_bound D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.uniformizer_spec.1, Q.valuation_eq_exp_neg_valuation_exponent hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : exists_surjective_residue_map_1 k x P (P.u⁻¹ * (rat_func_derivation k P.u x)⁻¹) = 1 := by
      have hu : exists_surjective_residue_map_1 k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using residue_uniformizer_zpow (k := k) P (-1)
      simp only [exists_surjective_residue_map_1, zpow_neg_one, rat_func_derivation_self_1 (padic_complex_valuation_bound P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, residue_zero_2 hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      residue_eq_zero_of_divisor_le hx hα (Finsupp.le_def.1 hle P)

end IntermediateFieldArithmetic
