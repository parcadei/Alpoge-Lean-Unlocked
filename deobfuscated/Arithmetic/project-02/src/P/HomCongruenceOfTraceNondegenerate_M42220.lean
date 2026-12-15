import P.ModelLiftingPrinciples_M75986
import P.FiniteDimensionalOfFiniteOrders_M03501

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

private theorem le_order_iff_low_coeffs_zero (d : ℕ) (x : k⸨X⸩) : -(d : ℤ) ≤ x.order ↔ ∀ i < -(d : ℤ), x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

private theorem subalgebra_smul_val (a : k) (f : A) : (a • f).1 = a • f.1 := by
  rw [Algebra.smul_def, laurent_series_smul_eq_mul]; rfl

variable (A) in
def hom_congruence_of_trace_nondegenerate (d : ℕ) : Submodule k A where
  carrier := {f | -(d : ℤ) ≤ f.1.order}
  add_mem' ha hb := (le_order_iff_low_coeffs_zero _ _).2 fun i hi => by
    simp [(le_order_iff_low_coeffs_zero _ _).1 ha i hi, (le_order_iff_low_coeffs_zero _ _).1 hb i hi]
  zero_mem' := by simp
  smul_mem' a f hf := (le_order_iff_low_coeffs_zero _ _).2 fun i hi => by
    rw [subalgebra_smul_val, HahnSeries.coeff_smul, (le_order_iff_low_coeffs_zero _ _).1 hf i hi, smul_zero]

theorem mem_pole_filtration_iff {d : ℕ} {f : A} : f ∈ hom_congruence_of_trace_nondegenerate A d ↔ -(d : ℤ) ≤ f.1.order := Iff.rfl

theorem taylor_valuation_estimate (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) {e : ℕ} (he : 2 * g ≤ e) :
    ∃ f : A, f ≠ 0 ∧ f.1.order = -e := by
  obtain ⟨C, hC, -, rfl⟩ := (c.specializes_to_endomorphism_polynomial.polynomial_linear_independence k g A).1 h.1 h.2
  obtain ⟨h1, h2⟩ := (c.specializes_to_endomorphism_polynomial.core_identity_2 k g C hC).2.1 e he
  have h0 : (C.f e).coeff (-(e : ℤ)) ≠ 0 := h1 ▸ one_ne_zero
  exact ⟨⟨C.f e, Algebra.subset_adjoin ⟨e, rfl⟩⟩, fun z => h0 (by rw [show C.f e = 0 from Subtype.ext_iff.1 z]; rfl),
    (HahnSeries.order_le_of_coeff_ne_zero h0).antisymm ((le_order_iff_low_coeffs_zero _ _).2 h2)⟩

theorem riemann_roch_dimension_bounds (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) (d : ℕ) : FiniteDimensional k (hom_congruence_of_trace_nondegenerate A d) ∧
    finrank k (hom_congruence_of_trace_nondegenerate A d) ≤ d + 1 ∧ d + 1 ≤ finrank k (hom_congruence_of_trace_nondegenerate A d) + g ∧
      (2 * g ≤ d → finrank k (hom_congruence_of_trace_nondegenerate A d) + g = d + 1) := by
  obtain ⟨h1, h2⟩ := id h
  set G := {k : ℕ | ∀ f ∈ A, f.order ≠ -k} with hG
  have hf := Set.finite_of_encard_eq_coe h2
  have hg : G.ncard = g := by simp [Set.ncard, h2]
  have e : {n : ℤ | ∃ v ∈ hom_congruence_of_trace_nondegenerate A d, v ≠ 0 ∧ (A.val.toAddMonoidHom v).order = n} =
      (fun e : ℕ => -(e : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, wed_100, -, rfl⟩
      have := h1 _ v.2
      have wed_100 := mem_pole_filtration_iff.1 wed_100
      have e : -((-v.1.order).toNat : ℤ) = v.1.order := by omega
      exact ⟨_, ⟨Set.mem_Iic.2 (by omega), fun H => H _ v.2 e.symm⟩, e⟩
    · rintro ⟨n, ⟨hn, H⟩, rfl⟩
      obtain ⟨f, hf, e⟩ : ∃ f ∈ A, f.order = -n := by simpa [hG] using H
      obtain rfl | h0 := eq_or_ne f 0
      · exact ⟨1, by simp [mem_pole_filtration_iff], one_ne_zero, by simpa using e⟩
      · exact ⟨⟨f, hf⟩, mem_pole_filtration_iff.2 (e ▸ by simpa using hn), fun z => h0 (Subtype.ext_iff.1 z), e⟩
  obtain ⟨fin, key⟩ := finite_dimensional_of_finite_orders_1 A.val.toAddMonoidHom Subtype.val_injective subalgebra_smul_val (hom_congruence_of_trace_nondegenerate A d)
    (e ▸ ((Set.finite_Iic d).sdiff).image _)
  rw [e, Set.ncard_image_of_injective _ fun a b => by simp] at key
  have s := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iic d) G (Set.finite_Iic d)
  have := Set.ncard_le_ncard (Set.inter_subset_right (s := Set.Iic d)) hf
  rw [Set.ncard_Iic_nat] at s
  refine ⟨fin, by omega, by omega, fun hd => ?_⟩
  rw [Set.inter_eq_right.2 fun i (hi : i ∈ G) => Set.mem_Iic.2 (le_of_not_ge fun hi' =>
    (taylor_valuation_estimate c h (hd.trans hi')).elim fun f H => hi _ f.2 H.2)] at s
  omega

end w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
