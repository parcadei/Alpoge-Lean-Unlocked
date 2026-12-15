import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.WeightedSeriesTerm_M01456
import P.DedekindNormBound_M61691
import P.SumExEqIteDvd_M71685
import P.NumberFieldConstantNonneg_M53053
import P.CardMulGaloisWeightLe_M26335
import P.ExistsGaloisLSeriesFamily_M54436
import P.FixedFieldGaloisComm_M11268
import P.LogarithmicErrorTerm_M58424
import P.SymmetricProductZeroEstimate_M20539
import P.VonMangoldtErrorBound_M34885

namespace Deduction_1
namespace ComplexLogIntegrals

open NumberField IsDedekindDomain

theorem dirichlet_estimate_three_halves (hFE : dirichlet_series_condition) (h_loc_17024 : Statement_3) (hhk : ideal_character_series_continuation)
    (h_loc_11950 : completed_function_growth_condition) (hr : dirichlet_series_condition_1) : dedekind_norm_bound_3 (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := is_admissible_shift.exists_galois_l_series_family hFE h_loc_17024 hhk h_loc_11950 hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ number_field_constant L := number_field_constant_nonneg L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L := by simp [is_admissible_shift.sum_ex_eq_ite_dvd_1]
  have hm : ∑ ψ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      number_field_constant L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [number_field_constant]
  have hcard : (is_admissible_shift.sum_ex_eq_ite_dvd_1 K L).card = Nat.card Gal(L/K) := by
    have e1 : (is_admissible_shift.sum_ex_eq_ite_dvd_1 K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold is_admissible_shift.sum_ex_eq_ite_dvd_1
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have exists_weighted_homogeneous_monic_relation : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, exists_weighted_homogeneous_monic_relation]
  have hM : ∑ ψ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (is_admissible_shift.residue_triple_fiber_sum hr σ n).re - t| ≤
        real_scale_function (number_field_constant L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := symmetric_product_zero_estimate (is_admissible_shift.sum_ex_eq_ite_dvd_1 K L) F (fun ψ => (is_admissible_shift.ideal_character_of_galois_character hr ψ).ideal_character_coefficient)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, is_admissible_shift.norm_galois_character]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (is_admissible_shift.galois_weight_nonneg σ n))
        (is_admissible_shift.galois_weight_le_real_part hr hab σ n), is_admissible_shift.galois_prime_sum_im_eq_zero hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ k - t| ≤
        real_scale_function (number_field_constant L) (Module.finrank ℚ L) 1 t + 2 * number_field_constant L * Real.log t := by
    intro t ht
    have height_pair_one : (2 : ℝ) ≤ t := by linarith
    have hlo_118 : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((is_admissible_shift.residue_triple_fiber_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (is_admissible_shift.galois_weight_le_real_part hr hab σ n))
    have hR1 := is_admissible_shift.galois_weight_error_sum_le hr hab σ t height_pair_one
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (is_admissible_shift.residue_triple_fiber_sum hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((is_admissible_shift.residue_triple_fiber_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (is_admissible_shift.residue_triple_fiber_sum hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((is_admissible_shift.residue_triple_fiber_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ n))
    rw [abs_of_nonneg hlo_118] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (is_admissible_shift.residue_triple_fiber_sum hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((is_admissible_shift.residue_triple_fiber_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : is_admissible_shift.galois_index_action σ 0 = 0 := by
    unfold is_admissible_shift.galois_index_action
    have he : {v ∈ frobenius_prime_set_1 σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v wed_100
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp wed_100.2)
    rw [he, Set.ncard_empty]
  have h_loc_21736 : is_admissible_shift.galois_index_action σ 1 = 0 := by
    unfold is_admissible_shift.galois_index_action
    have he : {v ∈ frobenius_prime_set_1 σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v wed_100
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp wed_100.2)
    rw [he, Set.ncard_empty]
  have h_loc_3471 := von_mangoldt_error_bound
    (fun n => (Nat.card Gal(L/K) : ℝ) * (is_admissible_shift.galois_index_action σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * is_admissible_shift.galois_weight σ n)
    (number_field_constant L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [h_loc_21736, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := is_admissible_shift.index_mul_log_le_galois_weight σ n
      have hb := is_admissible_shift.card_mul_galois_weight_le σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (is_admissible_shift.galois_index_action σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (is_admissible_shift.galois_weight σ n - (is_admissible_shift.galois_index_action σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [is_admissible_shift.galois_weight_prime_1 σ hp]
      ring)
    (fun n => is_admissible_shift.card_mul_galois_weight_le σ n)
    hψ x hx
  rw [← Finset.mul_sum] at h_loc_3471
  rw [is_admissible_shift.frobenius_count_eq_sum, is_admissible_shift.group_weight_of_commutative hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (is_admissible_shift.galois_index_action σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with h_loc_1758
  have e1 : S - 1 / g * LieStructureConstants x = (g * S - LieStructureConstants x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (number_field_constant L + N * Real.log x) * g =
      3 / 2 * √x * (number_field_constant L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact h_loc_3471

end ComplexLogIntegrals
end Deduction_1
