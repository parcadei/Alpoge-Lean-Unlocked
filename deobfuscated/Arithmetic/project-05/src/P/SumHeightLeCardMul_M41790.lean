module
public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

namespace number_field_ideal_factorization_condition_1

theorem sum_place_mult_eq_finrank_1 (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem sum_place_multiplicity_mul (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, sum_place_mult_eq_finrank_1]

theorem sum_height_le_card_mul {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end number_field_ideal_factorization_condition_1

open number_field_ideal_factorization_condition_1 in
theorem ideal_factorization_bound : number_field_ideal_factorization_condition_1 := by
  intro exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds ideal rational_parameter_subspace d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨h_le_8600, h_loc_23921⟩ := exists_bihomogeneous_coordinates F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have h_loc_9470 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have lie_103 : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with h_arg_6956
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [h_arg_6956, sum_place_multiplicity_mul, hd]; field_simp
  obtain ⟨n, hnI, form_nonneg_of_mem, hsize⟩ := witt_variable_renaming_of_polynomial_bounds F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, form_nonneg_of_mem, hden n hnI, ?_, ?_⟩
  ·
    have h_le_2447 : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := sum_height_le_card_mul z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ h_loc_9470]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have h_lt_325 : 0 ≤ L := by positivity
    have hle : lie_hom_of_commutator n ≤ L := by
      rw [(h_loc_23921 n n).2.2.2.2.2.2.2.2.1 L h_lt_325]
      intro v
      have wed_100 : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast form_nonneg_of_mem
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [h_arg_6956] at h1
        have : 2 * (d : ℝ) * number_field_log_bound F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log wed_100).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc lie_hom_of_commutator n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := rational_parameter_subspace F I n hnI form_nonneg_of_mem {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have mul_map_div_of_fixed : derivation_finset_prod (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (h_loc_23921 n n).2.2.2.2.2.2.2.1 form_nonneg_of_mem
    have h_le_2264 : derivation_finset_prod (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * number_field_log_bound F := by
      rw [mul_map_div_of_fixed]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * number_field_log_bound F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, sum_place_multiplicity_mul, hd]
            ring
    have h_loc_13710 : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * number_field_log_bound F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * number_field_log_bound F := by
      have : (0 : ℝ) ≤ number_field_log_bound F := by linarith
      positivity
    nlinarith

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
