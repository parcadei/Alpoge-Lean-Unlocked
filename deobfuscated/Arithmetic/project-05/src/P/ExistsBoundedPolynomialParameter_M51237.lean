module
public import P.MvPolynomialConditionOfConstantBound_M03587

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module AbcStatement_1 Polynomial

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem exists_uniform_coeff_height_bound (P : MvPolynomial (Fin 2) F) :
    ∃ g : ℕ, ∀ m, ht (P.coeff m) ≤ g := by
  obtain ⟨g, hg⟩ := exists_nat_ge (∑ m ∈ P.support, ht (P.coeff m))
  refine ⟨g, fun m ↦ ?_⟩
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (fun _ _ ↦ ht_nonneg_of_number_field _) hm).trans hg
  · rw [MvPolynomial.notMem_support_iff.mp hm, height_zero]
    exact Nat.cast_nonneg g

private theorem exists_bounded_polynomial_parameter {d : ℕ} (f : ProjectiveLineMap F d) (β : F) :
    ∃ g : ℕ, finrank ℚ F ≤ g ∧ bounded_projective_map g f ∧ ht β ≤ g := by
  choose c hc using fun e ↦ exists_uniform_coeff_height_bound (f.form e)
  obtain ⟨b, hb⟩ := exists_nat_ge (ht β)
  have hle (e : Fin 2) : (f.form e).totalDegree + c e ≤ ∑ e, ((f.form e).totalDegree + c e) :=
    Finset.single_le_sum (f := fun e ↦ (f.form e).totalDegree + c e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨finrank ℚ F + d + b + ∑ e, ((f.form e).totalDegree + c e), by omega,
    ⟨by omega, fun e ↦ ⟨by linarith [hle e], fun m ↦ (hc e m).trans ?_⟩⟩, hb.trans ?_⟩
  · exact_mod_cast (show c e ≤ _ by linarith [hle e])
  · exact_mod_cast (show b ≤ _ by omega)

end Field

private theorem exists_integer_polynomial_bound_1 (f : ℤ[X]) : ∃ g, genus_polynomial_condition_1 g f := by
  refine ⟨f.natDegree + ∑ i ∈ f.support, (f.coeff i).natAbs, Nat.le_add_right _ _, fun i ↦ ?_⟩
  by_cases hi : i ∈ f.support
  · have := Finset.single_le_sum (f := fun i ↦ (f.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (f.coeff i).natAbs ≤ _ by omega)
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact Int.natCast_nonneg _

theorem number_field_mvpoly_condition_holds : number_field_extension_property_9 := by
  refine ⟨fun F _ _ B ↦ ⟨fun h d f α β hd hα hfin h_le_8549 ↦ ?_, fun h d f α β hd hα hfin h_loc_6740 ↦ ?_⟩,
    fun B h f α hd hf hinf ↦ ?_⟩
  · obtain ⟨g, hF, hf, hβ⟩ := exists_bounded_polynomial_parameter f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_le_8549⟩
  · obtain ⟨g, hF, hf, hβ⟩ := exists_bounded_polynomial_parameter f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_loc_6740⟩
  · obtain ⟨g, hg⟩ := exists_integer_polynomial_bound_1 f
    exact ⟨B g, h g f α hg hd hf hinf⟩

end Corollaries_1.NumberFieldPolynomials_4
