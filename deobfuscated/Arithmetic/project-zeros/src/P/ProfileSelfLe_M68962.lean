module

public import P.AffineRelationSystem_M78906
public import P.ConcatenateIntervalsBound_M72443
public import P.ResidueCellEstimate_M85243
public import P.InvariantSiegelFamily_M68732
public import P.NegMulErrorBound_M48366
public import P.BoundedParameterSetAtZero_M54249
public import P.NumberFieldApproximationData_M04769
public import P.ProfileComparisonSelfLe_M45505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueDistribution_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem profile_self_le {P : RootEnumerationCertificate} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (h_le_3447 : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) : profile_comparison n (P.concatenate_intervals h η) (P.concatenate_intervals h η) ≤ m := by
  have trace_bound_of_entry_bounds : profile_comparison n (P.concatenate_intervals h η) (P.concatenate_intervals h η) = profile_comparison m (P.concatenate_intervals h η) (P.concatenate_intervals h η) := by
    unfold profile_comparison
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.concatenate_intervals h η j μ = 0 := by
      intro μ
      unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [trace_bound_of_entry_bounds]
  let g : com_125.FiniteSetWithZeroAndFinset := ⟨h, η, (matrix_sequence_bound_1.integer_scale η).toNat, hh, hη, h_le_3447⟩
  have h_loc_19803 : g.is_ball_bound (P.concatenate_intervals h η) := RootEnumerationCertificate.interval_condition_of_affine_relation hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.concatenate_intervals h η j μ ≤ 1 := by
    intro j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (RootEnumerationCertificate.concatenate_intervals_bound_1 hP h η).1
  refine (profile_comparison_self_le_2 h_loc_19803 h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((matrix_sequence_bound_1.integer_scale η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold matrix_sequence_bound_1.integer_scale
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h_loc_12435 : ((matrix_sequence_bound_1.integer_scale η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((matrix_sequence_bound_1.integer_scale η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem affine_root_family_bound {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → RootEnumerationCertificate} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (h_le_3447 : η ≤ 1 / 50) (hmn : m ≤ sc.n)
    (ha : ∀ α, (a α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) (ζ : ∀ α, ResidueCellEstimate w sc q ((a α).concatenate_intervals h η))
    (hζ : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) (X : characteristic_locus → ∀ _ : σ, ZMod q) (hX : siegel_uniformization_1 X) :
    isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  have h_mem_952 : ∀ α, (ζ α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) ^ 2 = ∑ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_mem_952 h_mem_952
  have pol_110 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have theta_addition_condition_of_plane_curve : ∀ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).norm_sq_eq_step_sum _ (hBc.1 α))).2
    have e2 := profile_self_le (n := sc.n) hh hη h_le_3447 hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, isi_100 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueDistribution_4
