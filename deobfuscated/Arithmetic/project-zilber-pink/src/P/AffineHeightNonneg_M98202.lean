import Mathlib
import P.WittCoordinateLift_M28223
import P.ExistsQuarticDuplicationMatrix_M72940
import P.SmallParameterValuation_M38332
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ReducedPeriodMatrixBounds_M15397
import P.AnalyticImpliesFiniteCondition_M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.IntegralLinearForms_1

open AnalyticFieldExtensions_1 AnalyticFieldExtensions_1.EllipticFieldExtensions

noncomputable section

theorem elliptic_field_finiteness : AnalyticFieldExtensions_1.EllipticFieldExtensions.dirichlet_simultaneous_approximation_1 := by
  intro k θ Q hQ
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) h_lt_421.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) h_lt_421
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, mem_subfield_of_algebraic_sequence, hu2, eva_108, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w wed_100 hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at wed_100 hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos h_lt_421, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ h_lt_421]
      linarith
  rcases Nat.lt_or_gt_of_ne eva_108 with h | h
  · exact key u1 mem_subfield_of_algebraic_sequence hu1 hu2 h heq
  · exact key mem_subfield_of_algebraic_sequence u1 hu2 hu1 h heq.symm

theorem weighted_eval_linear_combination {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    weighted_coordinate_eval (fun l => s * a l + t * a' l) P = weighted_coordinate_eval a P ^ s * weighted_coordinate_eval a' P ^ t := by
  unfold weighted_coordinate_eval
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem exists_nonzero_minor_of_linear_independent_1 {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, coordinate_minor_1 a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold coordinate_minor_1 at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem elliptic_field_independence_criterion : AnalyticFieldExtensions_1.EllipticFieldExtensions.exists_minor_bounded_coordinate_relations := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, h_arg_10373, mul_vec_mem_kernel⟩ := exists_nonzero_minor_of_linear_independent_1 a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |coordinate_minor_1 a a' p.1 p.2|) ⟨(i0, h_arg_10373), Finset.mem_univ _⟩
  have h_loc_2442 : ∀ l l' : Fin k, |coordinate_minor_1 a a' l l'| ≤ |coordinate_minor_1 a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : coordinate_minor_1 a a' j j' ≠ 0 := by
    intro h0
    have := h_loc_2442 i0 h_arg_10373
    rw [h0, abs_zero] at this
    exact mul_vec_mem_kernel (abs_nonpos_iff.mp this)
  have h_loc_15441 : j ≠ j' := by
    rintro rfl
    apply hM
    unfold coordinate_minor_1; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    h_loc_15441, hM, h_loc_2442, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coordinate_minor_1; ring
  · ring
  · ring
  · unfold coordinate_minor_1; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = coordinate_minor_1 a a' l j' := by unfold coordinate_minor_1; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact h_loc_2442 l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = coordinate_minor_1 a a' j l := by unfold coordinate_minor_1; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact h_loc_2442 j l
  · rw [weighted_eval_linear_combination P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [weighted_eval_linear_combination P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem affine_height_nonneg {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ residue_matrix_condition_6.affineHeight_1 t := by
  unfold residue_matrix_condition_6.affineHeight_1 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem weighted_eval_height_le {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : weighted_coordinate_eval b P ^ m = weighted_coordinate_eval e P) :
    (m : ℝ) * residue_matrix_condition_6.affineHeight_1 (weighted_coordinate_eval b P) ≤ ∑ j, |(e j : ℝ)| * residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have h_loc_22316 : ∀ c : Fin k → ℤ, weighted_coordinate_eval c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold weighted_coordinate_eval; rw [map_prod]; simp only [map_zpow₀, hx]
  have h_loc_19016 : ∀ z : K, residue_matrix_condition_6.affineHeight_1 (algebraMap K ℂ z) = residue_matrix_condition_6.affineHeight_1 z :=
    fun z => residue_matrix_condition_6.G.affine_height_map K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * residue_matrix_condition_6.affineHeight_1 z :=
    residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have ten_101 : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← h_loc_22316, ← h_loc_22316, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, ten_101]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [h_loc_22316 b, h_loc_19016]
  have hxj : ∀ j, residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) = residue_matrix_condition_6.affineHeight_1 (x j) := fun j => by rw [← hx j, h_loc_19016]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * residue_matrix_condition_6.affineHeight_1 (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * residue_matrix_condition_6.affineHeight_1 (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * residue_matrix_condition_6.affineHeight_1 (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * residue_matrix_condition_6.affineHeight_1 (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem elliptic_field_polynomial_criterion : AnalyticFieldExtensions_1.EllipticFieldExtensions.analytic_implies_finite_condition := by
  intro h_arg_4322 n k P a H Q hP0 h_loc_10405 h_loc_14008 ha0 harnack_imaginary_part hQ
  classical
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_loc_3705 : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one h_lt_421]; exact_mod_cast hQ
  obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ integer_tuple_size a := le_trans (Int.natAbs_pos.mpr mul_vec_mem_kernel) (nat_abs_le_tuple_size a i0)
  have h_ne_zero_1198 : (0 : ℝ) < (integer_tuple_size a : ℝ) := by exact_mod_cast hA1
  have h_loc_11681 : ∀ j, |(a j : ℝ)| ≤ (integer_tuple_size a : ℝ) := by
    intro j
    have h := nat_abs_le_tuple_size a j
    have h' : ((a j).natAbs : ℝ) ≤ (integer_tuple_size a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨wei_130, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, h_loc_14360, hb⟩ := h_arg_4322 k (fun j => (a j : ℝ) / (integer_tuple_size a : ℝ)) Q hQ
  have h_lt_1125 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h h_loc_3705
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have h_loc_19145 : ∀ j, (a j).natAbs = integer_tuple_size a → b j ≠ 0 := by
    intro j hj analytic_polynomial_condition_of_special_linear
    have h := hb j
    rw [analytic_polynomial_condition_of_special_linear, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos h_ne_zero_1198] at h
    have h2 : |(a j : ℝ)| = (integer_tuple_size a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self h_ne_zero_1198.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, h_loc_19145, ?_⟩
  · intro h0
    have hsup : integer_tuple_size a = (a wei_130).natAbs := hjm
    exact h_loc_19145 wei_130 hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (integer_tuple_size a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos h_ne_zero_1198]
      calc (u : ℝ) * (|(a j : ℝ)| / (integer_tuple_size a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one h_ne_zero_1198]; exact h_loc_11681 j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have h_loc_15219 : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast h_loc_14360
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (integer_tuple_size a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (integer_tuple_size a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (integer_tuple_size a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : weighted_coordinate_eval b P ^ (integer_tuple_size a) = weighted_coordinate_eval e P := by
      rw [weighted_eval_linear_combination P hP0, harnack_imaginary_part, one_zpow, mul_one, zpow_natCast]
    have hle := weighted_eval_height_le P hP0 h_loc_10405 b e (integer_tuple_size a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (integer_tuple_size a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((integer_tuple_size a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (integer_tuple_size a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos h_ne_zero_1198]
      have : (integer_tuple_size a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (integer_tuple_size a : ℝ)) - (b j : ℝ)| <
          (integer_tuple_size a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h h_ne_zero_1198
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (integer_tuple_size a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (h_loc_14008 j) (affine_height_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ h_lt_421]
    have abv_100 : (integer_tuple_size a : ℝ) * (residue_matrix_condition_6.affineHeight_1 (weighted_coordinate_eval b P) * (Q : ℝ)) ≤ (integer_tuple_size a : ℝ) * ((k : ℝ) * H) := by
      calc (integer_tuple_size a : ℝ) * (residue_matrix_condition_6.affineHeight_1 (weighted_coordinate_eval b P) * (Q : ℝ))
          = ((integer_tuple_size a : ℝ) * residue_matrix_condition_6.affineHeight_1 (weighted_coordinate_eval b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((integer_tuple_size a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) h_lt_421.le
        _ = (integer_tuple_size a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left abv_100 h_ne_zero_1198

theorem elliptic_extension_finite_condition : AnalyticFieldExtensions_1.EllipticFieldExtensions.laurent_chain_obstruction_at_zero := elliptic_field_polynomial_criterion elliptic_field_finiteness

theorem elliptic_extension_of_matrix_conditions (h1 : AnalyticFieldExtensions_1.EllipticFieldExtensions.coefficientNorm_1) (h2 : AnalyticFieldExtensions_1.EllipticFieldExtensions.nondegenerate_matrix_conditions) : AnalyticFieldExtensions_1.EllipticFieldExtensions.special_linear_family_concentration := by
  intro n k P a H Q d F h_diff_80 h_le_5518 h_loc_22416 hP0 h_loc_14008 ha0 harnack_imaginary_part hQ h_le_1278
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (h_loc_22416 j)).isAlgebraic
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_loc_24222, hbz, h_loc_19145, h_loc_13085⟩ := elliptic_extension_finite_condition n k P a H Q hP0 halg h_loc_14008 ha0 harnack_imaginary_part hQ
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_mem_2332 : weighted_coordinate_eval b P ∈ F := by
    unfold weighted_coordinate_eval
    exact prod_mem fun j _ => zpow_mem (h_loc_22416 j) (b j)
  have hα0 : weighted_coordinate_eval b P ≠ 0 := by
    unfold weighted_coordinate_eval
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have exists_weighted_homogeneous_monic_relation : (minpoly ℚ (weighted_coordinate_eval b P)).natDegree ≤ d := by
    have e : minpoly ℚ (weighted_coordinate_eval b P) = minpoly ℚ (⟨weighted_coordinate_eval b P, h_mem_2332⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨weighted_coordinate_eval b P, h_mem_2332⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) h_le_5518
  have h_loc_18111 : 1 ≤ (minpoly ℚ (weighted_coordinate_eval b P)).natDegree := minpoly.natDegree_pos (hint _ h_mem_2332)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans h_loc_18111 exists_weighted_homogeneous_monic_relation
  have h_loc_16199 : ∃ m : ℕ, 0 < m ∧ weighted_coordinate_eval b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (weighted_coordinate_eval b P) hα0 (hint _ h_mem_2332).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (weighted_coordinate_eval b P)).natDegree : ℝ) := by exact_mod_cast h_loc_18111
    have hed : ((minpoly ℚ (weighted_coordinate_eval b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ h_lt_421 (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (weighted_coordinate_eval b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, h_loc_17278⟩ := h_loc_16199
  have hfin : IsOfFinOrder (weighted_coordinate_eval b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h_loc_17278⟩
  have ho : 0 < orderOf (weighted_coordinate_eval b P) := hfin.orderOf_pos
  have h_loc_14323 : orderOf (weighted_coordinate_eval b P) ≤ 2 * d ^ 2 := h2 (weighted_coordinate_eval b P) m d hm h_loc_17278 exists_weighted_homogeneous_monic_relation
  have h_loc_4481 : ((orderOf (weighted_coordinate_eval b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast h_loc_14323
  refine ⟨fun j => (orderOf (weighted_coordinate_eval b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply analytic_polynomial_condition_of_special_linear
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : weighted_coordinate_eval (fun j => (orderOf (weighted_coordinate_eval b P) : ℤ) * b j) P = weighted_coordinate_eval b P ^ orderOf (weighted_coordinate_eval b P) := by
      unfold weighted_coordinate_eval
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul h_loc_4481 (h_loc_24222 j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (h_loc_19145 j hj)

theorem nat_abs_eq_tuple_size_of_maximal {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = integer_tuple_size c := by
  apply le_antisymm (nat_abs_le_tuple_size c j)
  unfold integer_tuple_size
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem linear_independence_of_coefficient_norm (h1 : AnalyticFieldExtensions_1.EllipticFieldExtensions.coefficientNorm_1) (h2 : AnalyticFieldExtensions_1.EllipticFieldExtensions.nondegenerate_matrix_conditions) : AnalyticFieldExtensions_1.EllipticFieldExtensions.exists_degree_bounded_coordinate_relations_1 := by
  intro n k P a a' H Q d F h_diff_80 h_le_5518 h_loc_22416 hP0 h_loc_14008 hind ha ha' hQ h_le_1278
  obtain ⟨j, j', c, c', h_loc_15441, hM, -, hcj, h_lt_1152, h_arg_13034, h_arg_7534, nonvanishing_on_closed_ball_of_frequently, h_arg_3080, hyc, h_loc_18765⟩ :=
    elliptic_field_independence_criterion n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have h_ne_zero_1184 : c' ≠ 0 := fun h0 => hM (by rw [← h_arg_7534, h0]; rfl)
  obtain ⟨e, -, h_loc_11337, h_loc_19195, h_lt_176, h_arg_1453⟩ :=
    elliptic_extension_of_matrix_conditions h1 h2 n k P c H Q d F h_diff_80 h_le_5518 h_loc_22416 hP0 h_loc_14008 hc0 hyc hQ h_le_1278
  obtain ⟨e', -, h_arg_2473, h_loc_16107, h_le_2054, h_arg_14721⟩ :=
    elliptic_extension_of_matrix_conditions h1 h2 n k P c' H Q d F h_diff_80 h_le_5518 h_loc_22416 hP0 h_loc_14008 h_ne_zero_1184 h_loc_18765 hQ h_le_1278
  refine ⟨j, j', e, e', h_loc_15441, ?_, h_lt_176 j' h_lt_1152, h_le_2054 j h_arg_13034, ?_, h_loc_19195, h_loc_16107, h_loc_11337, h_arg_2473⟩
  · exact h_arg_1453 j (nat_abs_eq_tuple_size_of_maximal c j (by rw [hcj]; exact nonvanishing_on_closed_ball_of_frequently))
  · exact h_arg_14721 j' (nat_abs_eq_tuple_size_of_maximal c' j' (by rw [h_arg_7534]; exact h_arg_3080))

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.IntegralLinearForms_1
