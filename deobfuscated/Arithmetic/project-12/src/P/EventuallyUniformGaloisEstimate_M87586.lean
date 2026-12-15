module

public import P.WittLiftOfCoordinateCongruence_M33619

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ThetaMeasureMatrices
open int_102 int_102.Sub

theorem integral_le_of_shift_difference {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (symmetric_shear_conjugation : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => symmetric_shear_conjugation a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def theta_subobject (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  is_unit_of_specialized_block_matrix (cast_int_matrix K v) fun i => (y i).step (a - β i)

theorem filtration_step_difference (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    weighted_matrix_bound_1 v y β a = Fin_101.eta_100 (theta_subobject v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [weighted_matrix_bound_1, integral_matrix_block_compatibility, theta_subobject]

theorem theta_subobject_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (theta_subobject v y β) :=
  fun _ _ h => matrix_subspace_mono _ fun i => (y i).anti (sub_le_sub_right h _)

theorem gradient_le_theta_subobject (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).homogeneous_gradient_estimate (fun j => (v j i : K)) ≤ theta_subobject v y β a :=
  gradient_estimate_le_matrix_bound (cast_int_matrix K v) (fun i => (y i).step (a - β i)) i

theorem subgradient_estimate_of_antitone [DecidableEq ρ] (hm : M.paired_integrals_eq_diagonal = 1) {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v) {y : κ → M.F}
    {β sh : κ → ℝ} (h_loc_20222 : ∀ β', differentiable_at_jacobian_det v y β + ∑ i, sh i * (β' i - β i) ≤ differentiable_at_jacobian_det v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (symmetric_shear_conjugation : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).homogeneous_gradient_estimate (fun j => (v j k : K)) ≤ theta_subobject v y β a)
    (h₂ : ∀ a, c < a → Fin_101.eta_100 (M := M) (theta_subobject v y β a ⊔ ((y k).step (a - δ - β k)).homogeneous_gradient_estimate fun j => (v j k : K)) -
      Fin_101.eta_100 (theta_subobject v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, theta_subobject v y β' a ≤ theta_subobject v y β a ⊔ ((y k).step (a - δ - β k)).homogeneous_gradient_estimate fun j => (v j k : K) :=
    fun a => witt_lift_of_coordinate_congruence fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (gradient_le_theta_subobject v y β a i).trans le_sup_left
  have hint := integrable_weighted_coordinates hm wed_100 y
  have key := integral_le_of_shift_difference ((hint β').sub (hint β)) hg symmetric_shear_conjugation hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := h_loc_20222 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, differentiable_at_jacobian_det, differentiable_at_jacobian_det] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := Fin_101.ratio_multiplier_mono ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, filtration_step_difference]
    linarith
  · have := Fin_101.ratio_multiplier_mono (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, filtration_step_difference]
    linarith

structure ColumnJoinFiltration [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = is_unit_of_specialized_block_matrix 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ homogeneous_gradient_estimate (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def extend_coordinates_2 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def eventually_uniform_galois_estimate (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem integer_matrix_condition_from_cols_one [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    integer_matrix_condition_4 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem cast_from_cols_inl [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace ColumnJoinFiltration
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : ColumnJoinFiltration y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (theta_pos_1 : 0 < ϑ)
include h

theorem succ_le_two_pow_succ (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.succ_le_two_pow_succ ⟨k, hk⟩)

theorem extrapolation_le_uniform_bound (i : Fin n) : homogeneous_gradient_estimate (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_assignments_eq_double_sum (hm : M.paired_integrals_eq_diagonal = 1) :
    ∑ k, Sum.elim (fun j => Fin_101.eta_100 ((y j).step (b j)))
      (fun i : Fin n => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)),
    Finset.sum_range_sub (fun i => Fin_101.eta_100 (S i)), h.zero, h.last, rank_of_coordinate_family, Fin_101.rank_top_eq_card, hm]
  ring

include hξ theta_pos_1

theorem subobject_le_theta_of_threshold_bound {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ theta_subobject (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) a := by
  have h_loc_11991 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine witt_lift_of_coordinate_congruence fun j => le_trans ?_ (gradient_le_theta_subobject _ _ _ a (.inl j))
    rw [cast_from_cols_inl]
    refine gradient_estimate_mono _ ?_
    simp only [extend_coordinates_2, eventually_uniform_galois_estimate, Sum.elim_inl, Mri_100.smul_step_bounds hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ h_loc_11991]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (gradient_le_theta_subobject _ _ _ a (.inr ⟨k, hk⟩)))
    refine gradient_estimate_mono _ ?_
    simp only [extend_coordinates_2, eventually_uniform_galois_estimate, Sum.elim_inr, Mri_100.zero_step]
    rw [ite_eq_left (by linarith)]

variable (hm : M.paired_integrals_eq_diagonal = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_loc_20222 : ∀ β', differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) + ∑ i, sh i * (β' i - eventually_uniform_galois_estimate n b ξ ϑ i) ≤
    differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) β')
include hm h_loc_20222

theorem successive_measure_difference_bound (i : Fin n) : sh (.inr i) ≤ Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i) := by
  have hC : 0 ≤ Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i) := sub_nonneg.2 (Fin_101.ratio_multiplier_mono (h.succ_le_two_pow_succ i))
  set C := Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i) with h_loc_13171
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' idempotent_1 => by
    by_cases h' : a' ≤ c
    · simp [h', idempotent_1.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := subgradient_estimate_of_antitone hm (integer_matrix_condition_from_cols_one v) h_loc_20222 (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) theta_pos_1 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (gradient_estimate_mono _ le_top).trans ((h.extrapolation_le_uniform_bound i).trans (h.subobject_le_theta_of_threshold_bound hξ theta_pos_1 i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [extend_coordinates_2, Sum.elim_inr, Mri_100.zero_step, show eventually_uniform_galois_estimate n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (rank_increment_bound (h.subobject_le_theta_of_threshold_bound hξ theta_pos_1 i.2.le (by linarith)) _).trans ?_
      rw [h_loc_13171, h.succ i]
      exact le_rfl
    · rw [homogeneous_gradient_estimate, int_102.Sub.map_bot_1, sup_bot_eq, sub_self]

theorem coordinate_measure_le_shifted_step (j : ρ) : sh (.inl j) ≤ Fin_101.eta_100 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have h_loc_11991 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (extend_coordinates_2 n y ξ (.inl j)).step (a - eventually_uniform_galois_estimate n b ξ ϑ (.inl j)) :=
    fun _ _ idempotent_1 => (extend_coordinates_2 n y ξ (.inl j)).anti (sub_le_sub_right idempotent_1 _)
  have key := subgradient_estimate_of_antitone hm (integer_matrix_condition_from_cols_one v) h_loc_20222 (.inl j)
    (g := fun a => Fin_101.eta_100 ((extend_coordinates_2 n y ξ (.inl j)).step (a - eventually_uniform_galois_estimate n b ξ ϑ (.inl j))))
    (fun _ _ idempotent_1 => Fin_101.ratio_multiplier_mono (hanti idempotent_1)) (fun _ => Fin_101.subspace_measure_nonneg_1 _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.subobject_le_theta_of_threshold_bound hξ theta_pos_1 le_rfl ha))
    fun a _ => relative_rank_eq_rank_sub _ (hanti (sub_le_self a zero_le_one)) (gradient_le_theta_subobject _ _ _ a _)
  simp only [extend_coordinates_2, eventually_uniform_galois_estimate, Sum.elim_inl, Mri_100.smul_step_bounds hξ] at key
  convert key using 3
  field_simp
  ring
end ColumnJoinFiltration

theorem step_measure_tendsto_of_exp_shift (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Fin_101.eta_100 (y.step (b - c / Real.exp t))) atTop (𝓝 (Fin_101.eta_100 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ CompleteValuedLattice.tendsto_val_iinf hanti

end ThetaMeasureMatrices
end Ari_102
