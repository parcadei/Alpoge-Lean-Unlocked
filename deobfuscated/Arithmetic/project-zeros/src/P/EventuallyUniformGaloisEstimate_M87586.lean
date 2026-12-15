module

public import P.WittLiftOfCoordinateCongruence_M33619

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ThetaMeasureMatrices
open int_102 int_102.Sub

theorem integral_le_of_shift_difference {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (symmetric_shear_conjugation : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have noe_100 : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => symmetric_shear_conjugation a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, noe_100⟩)]
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def theta_subobject (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  is_unit_of_specialized_block_matrix (cast_int_matrix K v) fun i => (y i).step (a - β i)

theorem filtration_step_difference (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    weighted_matrix_bound_1 v y β a = Fin_101.eta_100 (theta_subobject v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold weighted_matrix_bound_1 theta_subobject
  rw [integral_matrix_block_compatibility]
theorem theta_subobject_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (theta_subobject v y β) := by
  exact fun a a' idempotent_1 => matrix_subspace_mono _ fun i => (y i).anti (by linarith)
theorem gradient_le_theta_subobject (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).homogeneous_gradient_estimate (fun j => (v j i : K)) ≤ theta_subobject v y β a := by
  exact gradient_estimate_le_matrix_bound (M := M.toint_102) (cast_int_matrix K v) (fun i => (y i).step (a - β i)) i
theorem subgradient_estimate_of_antitone [DecidableEq ρ] (hm : M.paired_integrals_eq_diagonal = 1) {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (h_loc_20222 : ∀ β', differentiable_at_jacobian_det v y β + ∑ i, sh i * (β' i - β i) ≤ differentiable_at_jacobian_det v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (symmetric_shear_conjugation : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).homogeneous_gradient_estimate (fun j => (v j k : K)) ≤ theta_subobject v y β a)
    (h₂ : ∀ a, c < a → Fin_101.eta_100 (M := M)
      (theta_subobject v y β a ⊔ ((y k).step (a - δ - β k)).homogeneous_gradient_estimate fun j => (v j k : K)) -
      Fin_101.eta_100 (theta_subobject v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, Fin_101.eta_100 (theta_subobject v y β' a) ≤
      Fin_101.eta_100 (theta_subobject v y β a ⊔ ((y k).step (a - δ - β k)).homogeneous_gradient_estimate fun j => (v j k : K)) := fun a =>
    Fin_101.subspace_measure_strict_mono.monotone <| witt_lift_of_coordinate_congruence fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (gradient_le_theta_subobject v y β a i).trans le_sup_left
  have hi := integral_le_of_shift_difference
    ((integrable_weighted_coordinates hm wed_100 y β').sub (integrable_weighted_coordinates hm wed_100 y β)) hg symmetric_shear_conjugation hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, filtration_step_difference]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, filtration_step_difference]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (integrable_weighted_coordinates hm wed_100 y β') (integrable_weighted_coordinates hm wed_100 y β)] at hi
  have := h_loc_20222 β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold differentiable_at_jacobian_det at this
  exact le_of_mul_le_mul_right (by linarith) hδ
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
    integer_matrix_condition_4 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem cast_from_cols_inl [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace ColumnJoinFiltration
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : ColumnJoinFiltration y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (theta_pos_1 : 0 < ϑ)
include h

theorem succ_le_two_pow_succ (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.succ_le_two_pow_succ ⟨m, by omega⟩)
theorem extrapolation_le_uniform_bound (i : Fin n) : homogeneous_gradient_estimate (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_assignments_eq_double_sum (hm : M.paired_integrals_eq_diagonal = 1) :
    ∑ k, Sum.elim (fun j => Fin_101.eta_100 ((y j).step (b j)))
      (fun i : Fin n => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => Fin_101.eta_100 (S i)) n
  rw [h.last, Fin_101.rank_top_eq_card, hm, mul_one, h.zero, rank_of_coordinate_family, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ theta_pos_1

theorem subobject_le_theta_of_threshold_bound {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ theta_subobject (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (witt_lift_of_coordinate_congruence fun j => ?_)
    have hj := gradient_le_theta_subobject (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) a (.inl j)
    rw [cast_from_cols_inl] at hj
    simp only [extend_coordinates_2, eventually_uniform_galois_estimate, Sum.elim_inl, Mri_100.smul_step_bounds hξ] at hj
    refine (gradient_estimate_mono _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := gradient_le_theta_subobject (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - eventually_uniform_galois_estimate n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [eventually_uniform_galois_estimate, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show extend_coordinates_2 n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, Mri_100.zero_step, if_pos hz] at hc
variable (hm : M.paired_integrals_eq_diagonal = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_loc_20222 : ∀ β', differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) +
      ∑ i, sh i * (β' i - eventually_uniform_galois_estimate n b ξ ϑ i) ≤
    differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) β')
include hm h_loc_20222

theorem successive_measure_difference_bound (i : Fin n) : sh (.inr i) ≤ Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i) := by
  have hD0 : 0 ≤ Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i) :=
    sub_nonneg.2 (Fin_101.subspace_measure_strict_mono.monotone (h.succ_le_two_pow_succ i))
  refine (subgradient_estimate_of_antitone
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (integer_matrix_condition_from_cols_one v) h_loc_20222 (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    theta_pos_1 (fun a ha => (gradient_estimate_mono _ le_top).trans ((h.extrapolation_le_uniform_bound i).trans
      (h.subobject_le_theta_of_threshold_bound hξ theta_pos_1 (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (Fin_101.subspace_measure_strict_mono.monotone (sup_le_sup_left (gradient_estimate_mono _ le_top) _)) _).trans
      ((rank_increment_bound (h.subobject_le_theta_of_threshold_bound hξ theta_pos_1 i.isLt.le ha') (homogeneous_gradient_estimate (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - eventually_uniform_galois_estimate n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [eventually_uniform_galois_estimate, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show extend_coordinates_2 n y ξ (.inr i) = 0 from rfl, Mri_100.zero_step, if_neg hz,
      sup_eq_left.2 ((gradient_estimate_mono _ bot_le).trans
        (gradient_le_theta_subobject (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) a (.inr i)))]
    simp
theorem coordinate_measure_le_shifted_step (j : ρ) : sh (.inl j) ≤ Fin_101.eta_100 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (subgradient_estimate_of_antitone (g := fun a => Fin_101.eta_100 ((y j).step ((a - eventually_uniform_galois_estimate n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (integer_matrix_condition_from_cols_one v) h_loc_20222 (.inl j)
    (fun a a' idempotent_1 => Fin_101.subspace_measure_strict_mono.monotone ((y j).anti (by gcongr)))
    (fun a => Fin_101.subspace_measure_nonneg_1 _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.subobject_le_theta_of_threshold_bound hξ theta_pos_1 le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := gradient_le_theta_subobject (Matrix.fromCols 1 v) (extend_coordinates_2 n y ξ) (eventually_uniform_galois_estimate n b ξ ϑ) a (.inl j)
    simp only [extend_coordinates_2, Sum.elim_inl, Mri_100.smul_step_bounds hξ] at hb ⊢
    exact relative_rank_eq_rank_sub _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [eventually_uniform_galois_estimate, Sum.elim_inl]
    field_simp
    ring
end ColumnJoinFiltration

theorem step_measure_tendsto_of_exp_shift (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Fin_101.eta_100 (y.step (b - c / Real.exp t))) atTop
      (𝓝 (Fin_101.eta_100 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := CompleteValuedLattice.tendsto_val_iinf hanti
  rwa [e] at this
end ThetaMeasureMatrices
end Ari_102
