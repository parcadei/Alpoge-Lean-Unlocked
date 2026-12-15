import P.InterpolationOfCodimension_M09759

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {g k : ℕ} {C : FixedPairDecomposition ℂ g}

private def fixed_pair_coefficient (C : FixedPairDecomposition ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem gap_coefficient_eq_zero (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : j ∈ C.card_mul_error_le) : fixed_pair_coefficient C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem exists_filtered_section_pair (cl : Bou_101) (hC : C.theta_value_entry_nonvanishing) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.card_mul_error_le} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.card_mul_error_le} => fixed_pair_coefficient C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, coe_smul_1, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      fixed_pair_coefficient, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.exists_optimal_coeff_minor _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.exists_optimal_coeff_minor _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := exists_laurent_order_bound y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • fixed_pair_coefficient C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, coe_smul_1, fixed_pair_coefficient] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.card_mul_error_le
  · rw [gap_coefficient_eq_zero hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem subalgebra_bound_of_finite_codimension (cl : Bou_101) (admissible_polynomial_family_estimate : differential_field_hypothesis) (hC : C.theta_value_entry_nonvanishing)
    (e : Module.Basis {j : ℕ // j ∉ C.card_mul_error_le} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (h_le_3772 : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.card_mul_error_le))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := interpolation_of_codimension cl admissible_polynomial_family_estimate hC A' hδ hk h_le_3772 y
  have hy : y = y' + ∑ j, a j • fixed_pair_coefficient C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul_1, fixed_pair_coefficient] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.card_mul_error_le
  · rw [gap_coefficient_eq_zero hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem laurent_condition_linear_combination (cl : Bou_101) (hC : C.theta_value_entry_nonvanishing) (e : Module.Basis {j : ℕ // j ∉ C.card_mul_error_le} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.card_mul_error_le)
    (a : ((Finset.range k).subtype (· ∉ C.card_mul_error_le)) → ℂ) :
    laurent_series_condition k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.card_mul_error_le)), a i • e i : C.ring).1 := by
  have hf : laurent_series_condition k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul_1, he]
  refine hf.laurent_condition_add_lower (laurent_order_condition_2.pol_100 fun i _ => laurent_order_condition_2.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
