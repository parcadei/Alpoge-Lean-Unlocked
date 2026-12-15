import P.AdjointGeneratingTriple_M27980
import P.ShiftFiltrationBound_M65033
import P.AevalPreservesCongruence_M34102
import P.MaskedCoefficientBot_M86432
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

theorem sum_ioc_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem sum_ioc_add_right (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem shifted_step_apply_1 {A : DenseRationalPlaceSystem} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem filtration_step_sum_bound {A : DenseRationalPlaceSystem} {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have h_mem_436 : weighted_atlas_transform.is_bounded_integral_filtration y (R + L + a.natAbs) := hy.hei_100 (by omega)
  have hrM : weighted_atlas_transform.is_bounded_integral_filtration (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_bound a L hy).hei_100 (by omega)
  have hyI := h_mem_436.integral_step_eq_sum_1 χ h₀ h₁
  have h_loc_1499 : ∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_step_eq_sum_1 χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_loc_1499
  have hlo_118 : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have h_lt_325 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_loc_6413
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exists_computable_growth_exponent.high _ hj', h₀]
    have hyS := sum_ioc_split (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_loc_17256 := sum_ioc_split (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have h_loc_3034 := sum_ioc_split (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := sum_ioc_split (fun i =>
        χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_loc_20222 := sum_ioc_add_right (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [shifted_step_apply_1, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [shifted_step_apply_1, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_loc_1499).symm

theorem truncate_constant_filtration {A : DenseRationalPlaceSystem} (a c : ℝ) (k : ℝ≥0) :
    number_field_zeta_condition.NumberFieldApproximationData.com_108 a k (Mri_100.const c : A.M.F) = Mri_100.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step, Mri_100.const_step, Mri_100.const_step, Mri_100.const_step]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem finite_prime_condition_holds : finite_prime_condition := by
  intro A d q n y R L a hn hfin outside_exceptional_primes hL
  have eventually_polynomial_condition : A.type_a_weight_parity_condition (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.sub_le_sub_of_step number_field_zeta_condition.NumberFieldApproximationData.comap_measure_bound
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have h_loc_19877 := filtration_step_sum_bound outside_exceptional_primes a L (fun S => d.deg S) d.degree_bound_of_coordinates_mem d.degree_top_1
  have regroup_matrix_sum := filtration_step_sum_bound outside_exceptional_primes a L (fun S => A.local_subspace_mass q S n) (masked_coefficient_bot q n)
      (top_coeff_eq_zero_of_density_eq_zero q hn)
  have h_mem_2247 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨eventually_polynomial_condition, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_bound a L outside_exceptional_primes, ?_, ?_, ?_, ?_⟩
  · simp only [SubspaceDegree.D]
    linarith
  · have center : dist y (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)) = isi_100 y.exists_maximal_ideal_of_valuation := by
      have e := Mri_100.squared_distance_expansion hm y (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (matrix_norm_nonneg _) two_ne_zero).1 e
    calc isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).exists_maximal_ideal_of_valuation
        ≤ dist (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y)
            (Mri_100.const (max (min (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y) (a : ℝ)) (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y + -((L : ℝ≥0) : ℝ)))) :=
          Mri_100.valuation_bound_le_dist_const hm _ _
      _ = dist (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y)
            (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y) : A.M.F)) := by
              rw [truncate_constant_filtration]
      _ ≤ dist y (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)) := number_field_zeta_condition.NumberFieldApproximationData.comap_dist_le _ _
      _ = isi_100 y.exists_maximal_ideal_of_valuation := center
  · intro P
    ext1
    funext c
    rw [DenseRationalPlaceSystem.map_to_residue_field_step, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step]
    split_ifs <;> rfl
  · obtain ⟨c, hc, exists_integral_tuple_of_valuation_bounds⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => projective_residue_value d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have h_loc_17874 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => projective_residue_value d q n (y.step (j : ℝ))) _ exists_integral_tuple_of_valuation_bounds
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at h_loc_17874
    have expand : ∑ i ∈ Finset.Ioc a (a + L), projective_residue_value d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.local_subspace_mass q (y.step (i : ℝ)) n := by
      simp only [projective_residue_value, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.local_subspace_mass q (y.step c) n) =
        Real.log q * (∫ c, A.local_subspace_mass q ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.local_subspace_mass q (y.step (i : ℝ)) n := by
      rw [regroup_matrix_sum, mul_add]
    simp only [prime_local_weight_1, SubspaceDegree.D]
    rw [eq_step_integral_of_vanishing q eventually_polynomial_condition.1 hn, eq_step_integral_of_vanishing q hfin.1 hn]
    linarith

end w_arith.E.BlockNormalForm
