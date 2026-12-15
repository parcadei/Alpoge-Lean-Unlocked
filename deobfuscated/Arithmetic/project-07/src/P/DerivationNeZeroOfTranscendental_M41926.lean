module
public import P.ExtensionDegreeBound_M03397

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Module Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem adjoin_inv_eq_adjoin_3 (t : K) : k⟮t⟯ = k⟮t⁻¹⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self k t)

private def transport_intermediate_field_basis {A B : IntermediateField k K} (h : A = B) {ι : Type} (b : Basis ι A K) :
    Basis ι B K :=
  Basis.mk (v := b) (by subst h; exact b.linearIndependent) (by subst h; exact b.span_eq.ge)

private theorem basis_transport_apply {A B : IntermediateField k K} (h : A = B) {ι : Type}
    (b : Basis ι A K) (i : ι) : transport_intermediate_field_basis h b i = b i :=
  Basis.mk_apply _ _ _

private theorem trace_congr_intermediate_field_2 {A B : IntermediateField k K} (h : A = B) (x : K) :
    ((Algebra.trace B K x : B) : K) = ((Algebra.trace A K x : A) : K) := by
  subst h
  rfl

private theorem trace_scalar_mul {A : IntermediateField k K} (c : A) (x : K) :
    ((Algebra.trace A K ((c : K) * x) : A) : K) = (c : K) * ((Algebra.trace A K x : A) : K) := by
  have h := (Algebra.trace A K).map_smul c x
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, smul_eq_mul] at h
  rw [h, IntermediateField.coe_mul]

private theorem derivation_ne_zero_of_transcendental_1 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

private def inverse_generator_power_unit {t : K} (ht : t ≠ 0) (n : ℕ) : (k⟮t⁻¹⟯)ˣ :=
  Units.mk0 ⟨t⁻¹ ^ n, pow_mem (mem_adjoin_simple_self k t⁻¹) n⟩ (by
    intro h
    have h' := congrArg (fun x : k⟮t⁻¹⟯ => (x : K)) h
    simp [ht] at h')

private def inverse_parameter_basis (𝓑 : Med_100 k K) : Basis (Fin (𝓑.m + 1)) k⟮𝓑.t⁻¹⟯ K :=
  (transport_intermediate_field_basis (adjoin_inv_eq_adjoin_3 𝓑.t) 𝓑.ω).unitsSMul fun l =>
    inverse_generator_power_unit (derivation_ne_zero_of_transcendental_1 𝓑.transcendental) (𝓑.d l)

private theorem reduced_period_eq_div (𝓑 : Med_100 k K) (l : Fin (𝓑.m + 1)) :
    inverse_parameter_basis 𝓑 l = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by
  simp only [inverse_parameter_basis, Basis.unitsSMul_apply, basis_transport_apply, Units.smul_def,
    inverse_generator_power_unit, Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
  rw [inv_pow, div_eq_mul_inv, mul_comm]

private def period_matrix_entry_polynomial (𝓑 : Med_100 k K) (l l' a : Fin (𝓑.m + 1)) : k[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

private theorem normalized_basis_product_term (𝓑 : Med_100 k K) (l l' a : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') =
      aeval 𝓑.t⁻¹ (period_matrix_entry_polynomial 𝓑 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have ht := derivation_ne_zero_of_transcendental_1 𝓑.transcendental
  by_cases h0 : 𝓑.table l l' a = 0
  · simp [period_matrix_entry_polynomial, h0]
  have hle := 𝓑.transition_compatibility l l' a h0
  let := invertibleOfNonzero ht
  have key := eval₂_reflect_mul_pow (algebraMap k K) 𝓑.t (𝓑.d l + 𝓑.d l' - 𝓑.d a)
    (𝓑.table l l' a) (by omega)
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def] at key
  have ten_101 : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add]
    congr 1
    omega
  rw [period_matrix_entry_polynomial, ← key, ten_101]
  field_simp

private def invert_period_parameter (𝓑 : Med_100 k K) : Med_100 k K where
  t := 𝓑.t⁻¹
  transcendental := fun h => 𝓑.transcendental (IsAlgebraic.inv_iff.1 h)
  m := 𝓑.m
  ω := inverse_parameter_basis 𝓑
  d := 𝓑.d
  pow_zero_eq := by rw [reduced_period_eq_div, 𝓑.pow_zero_eq, 𝓑.d_zero, pow_zero, div_one]
  d_zero := 𝓑.d_zero
  d_pos := 𝓑.d_pos
  trace_power_specialization := by
    intro l hl
    have ht := derivation_ne_zero_of_transcendental_1 𝓑.transcendental
    apply Subtype.ext
    rw [reduced_period_eq_div, trace_congr_intermediate_field_2 (adjoin_inv_eq_adjoin_3 𝓑.t), div_eq_mul_inv,
      mul_comm]
    have hc : (𝓑.t ^ 𝓑.d l)⁻¹ ∈ k⟮𝓑.t⟯ :=
      inv_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _)
    have h := trace_scalar_mul (⟨_, hc⟩ : k⟮𝓑.t⟯) (𝓑.ω l)
    simp only at h
    rw [h, 𝓑.trace_power_specialization l hl]
    simp
  table := period_matrix_entry_polynomial 𝓑
  mul_eq := by
    intro l l'
    simp only [reduced_period_eq_div]
    rw [div_mul_div_comm, ← pow_add, 𝓑.mul_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => normalized_basis_product_term 𝓑 l l' a
  transition_compatibility := by
    intro l l' a h
    have h0 : 𝓑.table l l' a ≠ 0 := by
      rintro h0
      exact h (by simp [period_matrix_entry_polynomial, h0])
    have hle := 𝓑.transition_compatibility l l' a h0
    have hr : (period_matrix_entry_polynomial 𝓑 l l' a).natDegree ≤
        max (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a).natDegree := natDegree_reflect_le
    omega
  dual := fun l => 𝓑.t ^ 𝓑.d l * 𝓑.dual l
  trace_dual_basis_mul := by
    intro l l'
    have ht := derivation_ne_zero_of_transcendental_1 𝓑.transcendental
    apply Subtype.ext
    rw [reduced_period_eq_div, trace_congr_intermediate_field_2 (adjoin_inv_eq_adjoin_3 𝓑.t)]
    have hc : 𝓑.t ^ 𝓑.d l' * (𝓑.t ^ 𝓑.d l)⁻¹ ∈ k⟮𝓑.t⟯ :=
      mul_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _)
        (inv_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _))
    have h := trace_scalar_mul (⟨_, hc⟩ : k⟮𝓑.t⟯) (𝓑.ω l * 𝓑.dual l')
    simp only at h
    have hx : 𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.t ^ 𝓑.d l' * 𝓑.dual l') =
        𝓑.t ^ 𝓑.d l' * (𝓑.t ^ 𝓑.d l)⁻¹ * (𝓑.ω l * 𝓑.dual l') := by
      field_simp
    rw [hx, h, 𝓑.trace_dual_basis_mul l l']
    split_ifs with hll
    · subst hll
      simp [ht]
    · simp
  D := -(𝓑.t ^ 2 • 𝓑.D)
  derivation_eq := by
    have ht := derivation_ne_zero_of_transcendental_1 𝓑.transcendental
    simp only [Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz_inv,
      𝓑.derivation_eq]
    field_simp

theorem field_algebra_polynomial_criterion : exists_reduced_period_matrix_inverse_parameter := by
  intro k K _ _ _ _ 𝓑
  refine ⟨invert_period_parameter 𝓑, Equiv.refl _, rfl, fun l => reduced_period_eq_div 𝓑 l,
    fun l => rfl, fun f => ?_, fun l => rfl, fun l l' a j => ⟨revAt (𝓑.d l + 𝓑.d l' - 𝓑.d a) j,
      coeff_reflect _ _ _⟩⟩
  simp [invert_period_parameter, smul_eq_mul]

end Corollaries_1.Curves_1
