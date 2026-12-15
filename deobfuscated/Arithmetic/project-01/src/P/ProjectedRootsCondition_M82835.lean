import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.BoundedCoefficientFamily_M44476
import P.ExistsIntegralAdjointSeparator_M11158
import P.NumberFieldLocalConditionHolds_M68368
import P.ExtendFiveTupleEq_M85954
import P.FrameSubNeZero_M36858

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.WeierstrassArithmetic_2

open residue_matrix_condition_6 residue_matrix_condition_6.F residue_matrix_condition_6.G NumberField IsDedekindDomain

theorem sum_log_primes_le_twice (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have abv_100 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem projected_roots_condition (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem weierstrass_dedekind_estimate : weierstrass_reduction_to_dedekind_condition := by
  intro h_loc_9143 dimension_eq_1 h_finite_79 h_loc_12389 h_loc_23078 K _ _ W _ N T h_loc_24702 fr coordinate_bilinear_form h_le_2489
  classical
  have h_le_1119 := h_loc_24702.1
  have hM1 : 1 ≤ Core.valuation_intertwining_error_le coordinate_bilinear_form := Nat.one_le_pow _ _ (by omega)
  by_cases polynomial_valuation_data : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases h_loc_9143 K W N T h_loc_24702 polynomial_valuation_data fr coordinate_bilinear_form h_le_2489 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨exists_bounded_lattice_generators_1, h_loc_19729, hsub, -⟩ := h_finite_79 K W N T h_loc_24702 fr
  have hK0 : fr.frame_polynomial_map ≠ 0 := fun h => WeierstrassModel_1.frame_lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.frame_polynomial_map ≠ 1 := fun h => WeierstrassModel_1.frame_lambda_ne_one fr (congrArg Subtype.val h)
  obtain ⟨hlo_118, S, hS, hRS⟩ := h_loc_12389 (preserves_product_and_polynomial W) fr.frame_polynomial_map hK0 hK1
  let ι : preserves_product_and_polynomial W →+* AffineLieMorphism fr T :=
    (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)).codRestrict (AffineLieMorphism fr T) (fun a => hsub a a.2)
  have hD := (dimension_eq_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map (AffineLieMorphism fr T) ι).2
  have form_nonneg_of_mem : 1 ≤ Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) := Module.finrank_pos
  have h_le_5497 : Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) ≤ Module.finrank ℚ (preserves_product_and_polynomial W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (rat_adjoin_element fr.frame_polynomial_map).val.toLinearMap) Subtype.val_injective
  have has_matrix_derivative_at_ratio : (0 : ℝ) < (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_mem_2436 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map := by
    rw [hRS]; field_simp
  generalize Core.valuation_intertwining_error_le coordinate_bilinear_form = M at *
  set P := (discr (rat_adjoin_element fr.frame_polynomial_map)).natAbs.primeFactors with h_loc_20177
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let reduction_of_canonical_height_hypotheses : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)), (p : 𝓞 (preserves_product_and_polynomial W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (preserves_product_and_polynomial W) fr.frame_polynomial_map = 1 ∧ v.valuation (preserves_product_and_polynomial W) (1 - fr.frame_polynomial_map) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have spe_100 := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) reduction_of_canonical_height_hypotheses (fun p => Real.log p)
  have evr_100 : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    sum_log_primes_le_twice _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have blm_100 : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := projected_roots_condition ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have def_100 : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter reduction_of_canonical_height_hypotheses, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set vanishing_of_many_curve_points_2 := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter reduction_of_canonical_height_hypotheses with matrix_geometry_identity
    have h_mem_6 : ∀ p ∈ vanishing_of_many_curve_points_2, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ vanishing_of_many_curve_points_2, ∃ v ∈ S, (p : 𝓞 (preserves_product_and_polynomial W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, wed_100, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, wed_100⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 h_arg_7026 h_arg_11946 using hch
    have hinj : ∀ x ∈ vanishing_of_many_curve_points_2.attach, ∀ y ∈ vanishing_of_many_curve_points_2.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := h_arg_11946 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((h_loc_23078 (preserves_product_and_polynomial W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_mem_6 x.1 x.2) (h_arg_11946 x.1 x.2)).2 (y.1 : ℤ)
      have abv_100 : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast abv_100
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (h_mem_6 x.1 x.2) (h_mem_6 y.1 y.2)).1 h7)
    calc ∑ p ∈ vanishing_of_many_curve_points_2, Real.log p = ∑ x ∈ vanishing_of_many_curve_points_2.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach vanishing_of_many_curve_points_2 (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ vanishing_of_many_curve_points_2.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (h_mem_6 x.1 x.2).pos
          · exact ((h_loc_23078 (preserves_product_and_polynomial W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_mem_6 x.1 x.2) (h_arg_11946 x.1 x.2)).1
      _ = ∑ v ∈ vanishing_of_many_curve_points_2.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v wed_100
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 wed_100
            exact h_arg_7026 x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have par_102 := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ reduction_of_canonical_height_hypotheses p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, h_loc_18354⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, h_le_6398⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, h_loc_18354, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v wed_100
    by_contra hcon
    exact hnb ⟨v, wed_100, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map +
      (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (M : ℝ)) := by
    rw [h_mem_2436] at def_100
    linarith
  have h_le_1424 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have h_loc_4055 : (1 : ℝ) ≤ (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) := by exact_mod_cast form_nonneg_of_mem
  have h_loc_1497 : (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) ≤ (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) := by exact_mod_cast h_le_5497
  have hrd : weierstrass_field_constant (rat_adjoin_element fr.frame_polynomial_map) ≤ (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold weierstrass_field_constant
    have hpos : (0 : ℝ) < (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) := by ring
    linarith
  calc weierstrass_field_constant (rat_adjoin_element fr.frame_polynomial_map) ≤ (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right h_loc_1497 h_le_1424
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig has_matrix_derivative_at_ratio.le



end residue_matrix_condition_6.F.WeierstrassArithmetic_2

namespace residue_matrix_condition_6.F

theorem weierstrass_dedekind_bound : weierstrass_reduction_to_dedekind_condition := WeierstrassArithmetic_2.weierstrass_dedekind_estimate

end residue_matrix_condition_6.F
