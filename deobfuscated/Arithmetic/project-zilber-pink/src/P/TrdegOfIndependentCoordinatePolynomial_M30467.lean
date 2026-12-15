import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open Metric Matrix Filter Topology

structure RationalBoxApproximation (N : ℕ) where
  𝓗 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)
  U : Set (Fin N → ℂ)
  Z : Set (Fin N → ℂ)
  h : (Fin N → ℂ) → ℂ
  X : (Fin N → ℂ) → ℝ
  b : ℕ
  op : IsOpen U
  ana_103 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F U
  bounded_complexity_of_uniform_implication : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
  hh : h ∈ 𝓗 ∧ ∀ v ∈ U, h v ≠ 0
  blm_100 : 2 ≤ b
  block_diagonal_adjoint : ∀ p ∈ Z, (b : ℝ) ≤ X p ∧ closedBall p (3 / X p) ⊆ U
variable {N : ℕ} (s : RationalBoxApproximation N)
def SubspaceDivisorData (m e : ℕ) (F : (Fin N → ℂ) → ℂ) : Prop := m ≤ 3 ∧ (∃ H ∈ s.𝓗, ∀ v ∈ s.U, F v * s.h v ^ 2 ^ e = H v) ∧
  ∀ p ∈ s.Z, ∀ v ∈ closedBall p (m / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e
def complex_matrix_function_condition (m e : ℕ) {ι κ : Type} (A : (Fin N → ℂ) → Matrix ι κ ℂ) : Prop := ∀ i j, SubspaceDivisorData s m e (A · i j)
variable {s} {m m' e e' : ℕ} {F F' : (Fin N → ℂ) → ℂ} {p : Fin N → ℂ} {ι κ μ : Type}
theorem log_product_ratio_le_matrix_bound (h : p ∈ s.Z) : 2 ≤ s.X p := le_trans (by exact_mod_cast s.blm_100) (s.block_diagonal_adjoint p h).1
theorem fg_adjoin_and_is_transcendence_basis (h : p ∈ s.Z) (l : m ≤ m') : closedBall p (m / s.X p) ⊆ closedBall p (m' / s.X p) :=
  closedBall_subset_closedBall (div_le_div_of_nonneg_right (Nat.cast_le.2 l) (by linarith [log_product_ratio_le_matrix_bound h]))
theorem closed_ball_subset_domain (h : p ∈ s.Z) (l : m ≤ 3) : closedBall p (m / s.X p) ⊆ s.U := (fg_adjoin_and_is_transcendence_basis h l).trans (s.block_diagonal_adjoint p h).2
theorem ackermann_iterate_bound (h : p ∈ s.Z) (l : e ≤ e') : s.X p ^ 2 ^ e ≤ s.X p ^ 2 ^ e' :=
  pow_le_pow_right₀ (by linarith [log_product_ratio_le_matrix_bound h]) (Nat.pow_le_pow_right two_pos l)
namespace SubspaceDivisorData
theorem ana_103 (a : SubspaceDivisorData s m e F) : AnalyticOnNhd ℂ F s.U := fun v wed_100 => by
  obtain ⟨H, h, k⟩ := a.2.1
  refine ((s.ana_103 H h v wed_100).fun_div ((s.ana_103 _ s.hh.1 v wed_100).fun_pow (2 ^ e)) (pow_ne_zero _ (s.hh.2 v wed_100))).congr ?_
  filter_upwards [s.op.mem_nhds wed_100] with w hw
  rw [← k w hw, mul_div_cancel_right₀ _ (pow_ne_zero _ (s.hh.2 w hw))]
theorem mono (a : SubspaceDivisorData s m e F) (l : m' ≤ m) (l' : e ≤ e') : SubspaceDivisorData s m' e' F := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right two_pos l')
  exact ⟨l.trans a1, ⟨H * s.h ^ d, mul_mem h (pow_mem s.hh.1 _), fun v wed_100 => by
    rw [hd, pow_add, ← mul_assoc, k v wed_100]; rfl⟩, fun p z v wed_100 => (a3 p z v (fg_adjoin_and_is_transcendence_basis z l wed_100)).trans (ackermann_iterate_bound z l')⟩
theorem congr (a : SubspaceDivisorData s m e F) (h : ∀ v ∈ s.U, F' v = F v) : SubspaceDivisorData s m e F' :=
  ⟨a.1, let ⟨H, k, l⟩ := a.2.1; ⟨H, k, fun v wed_100 => h v wed_100 ▸ l v wed_100⟩, fun p z v wed_100 => h v (closed_ball_subset_domain z a.1 wed_100) ▸ a.2.2 p z v wed_100⟩
theorem reindex_bounded_family (h : F ∈ s.𝓗) (k : ∀ p ∈ s.Z, ∀ v ∈ closedBall p (3 / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e) : SubspaceDivisorData s 3 e F :=
  ⟨le_rfl, ⟨F * s.h ^ 2 ^ e, mul_mem h (pow_mem s.hh.1 _), fun _ _ => rfl⟩, k⟩
theorem const {a : ℂ} (l : m ≤ 3) (h : ‖a‖ ≤ s.b ^ 2 ^ e) : SubspaceDivisorData s m e fun _ => a :=
  (reindex_bounded_family (s.𝓗.algebraMap_mem a) fun p z _ _ => h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.block_diagonal_adjoint p z).1 _)).mono l le_rfl
theorem equivariant_parametrization_mul (a : SubspaceDivisorData s m e F) (a' : SubspaceDivisorData s m e F') : SubspaceDivisorData s m (e + 1) fun v => F v * F' v := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨-, ⟨H', h', k'⟩, h_le_5401⟩ := a'
  refine ⟨a1, ⟨H * H', mul_mem h h', fun v wed_100 => by rw [Pi.mul_apply, ← k v wed_100, ← k' v wed_100]; ring⟩, fun p z v wed_100 => ?_⟩
  rw [norm_mul, pow_succ, pow_mul, sq]
  exact mul_le_mul (a3 p z v wed_100) (h_le_5401 p z v wed_100) (norm_nonneg _) ((norm_nonneg _).trans (a3 p z v wed_100))
theorem mul (a : SubspaceDivisorData s m e F) (a' : SubspaceDivisorData s m e' F') : SubspaceDivisorData s m (e + e' + 1) fun v => F v * F' v :=
  (a.mono le_rfl (Nat.le_add_right _ _)).equivariant_parametrization_mul (a'.mono le_rfl (Nat.le_add_left _ _))
theorem pol_100 {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (c : t.card ≤ s.b ^ 2 ^ e) (a : ∀ i, SubspaceDivisorData s m e (F i)) :
    SubspaceDivisorData s m (e + 1) fun v => ∑ i ∈ t, F i v := by
  choose H h k using fun i => ((a i).mono le_rfl e.le_succ).2.1
  refine ⟨l, ⟨∑ i ∈ t, H i, sum_mem fun i _ => h i, fun v wed_100 => by
    rw [Finset.sum_mul, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => k i v wed_100⟩, fun p z v wed_100 => ?_⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (a i).2.2 p z v wed_100)).trans ?_
  rw [nsmul_eq_mul, pow_succ, pow_mul, sq]
  refine mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast c) (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.block_diagonal_adjoint p z).1 _)) ?_
  have := log_product_ratio_le_matrix_bound z; positivity
theorem signed_level_set_estimate (e : ℕ) : s.b ≤ s.b ^ 2 ^ e := Nat.le_self_pow (by positivity) _
theorem add (a : SubspaceDivisorData s m e F) (a' : SubspaceDivisorData s m e' F') : SubspaceDivisorData s m (e + e' + 1) fun v => F v + F' v :=
  (pol_100 (F := ![F, F']) Finset.univ a.1 (s.blm_100.trans (signed_level_set_estimate _)) (Fin.forall_fin_two.2
    ⟨a.mono le_rfl (Nat.le_add_right _ _), a'.mono le_rfl (Nat.le_add_left _ _)⟩)).congr fun v _ => by simp
theorem cont_diff_at_smul_fderiv_apply (a : SubspaceDivisorData s m e F) {c : ℂ} (h : ‖c‖ ≤ 2) : SubspaceDivisorData s m (e + 1) fun v => c * F v :=
  (const a.1 (h.trans (by exact_mod_cast s.blm_100.trans (signed_level_set_estimate e)))).equivariant_parametrization_mul a
theorem witt_filtration_finset_prod {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (a : ∀ i, SubspaceDivisorData s m e (F i)) :
    SubspaceDivisorData s m (e + t.card) fun v => ∏ i ∈ t, F i v := by
  classical
  induction t using Finset.induction_on with
  | empty => exact const (a := 1) l (by rw [norm_one]; exact_mod_cast one_le_two.trans (s.blm_100.trans (signed_level_set_estimate _)))
  | insert i t n ih =>
    rw [Finset.card_insert_of_notMem n]
    exact (((a i).mono le_rfl (Nat.le_add_right _ _)).equivariant_parametrization_mul ih).congr fun v _ => Finset.prod_insert n
theorem aev_100 (a : SubspaceDivisorData s (m + 1) e F) (j : Fin N) : SubspaceDivisorData s m (e + 1) fun v => fderiv ℂ F v (Pi.single j 1) := by
  have ana_103 := a.ana_103
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ e = q + 1 := ⟨2 ^ e - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  refine ⟨by omega, ⟨_, sub_mem (mul_mem (s.bounded_complexity_of_uniform_implication H h (Pi.single j 1)) (pow_mem s.hh.1 (q + 1))) (mul_mem (mul_mem (mul_mem
    (natCast_mem s.𝓗 (q + 1)) h) (pow_mem s.hh.1 q)) (s.bounded_complexity_of_uniform_implication _ s.hh.1 (Pi.single j 1))), fun v wed_100 => ?_⟩, fun p z v wed_100 => ?_⟩
  · have e1 : H =ᶠ[𝓝 v] fun w => F w * s.h w ^ (q + 1) := by
      filter_upwards [s.op.mem_nhds wed_100] with w hw
      rw [← k w hw, hq]
    have d := ((ana_103 v wed_100).differentiableAt.hasFDerivAt.fun_mul
      ((s.ana_103 _ s.hh.1 v wed_100).differentiableAt.hasFDerivAt.pow (q + 1))).fderiv
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
    rw [e1.fderiv_eq, d, ← k v wed_100, pow_succ 2, hq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  · have x := log_product_ratio_le_matrix_bound z
    have n : ∀ u : ℂ, ‖u‖ ≤ 1 / s.X p → v + u • Pi.single j 1 ∈ closedBall p ((m + 1 : ℕ) / s.X p) := fun u hu => by
      rw [mem_closedBall, Nat.cast_succ, add_div, add_comm _ (1 / _)]
      refine (dist_triangle _ v _).trans (add_le_add ?_ wed_100)
      rwa [dist_self_add_left, norm_smul, Pi.norm_single, norm_one, mul_one]
    have l : ∀ u : ℂ, HasDerivAt (fun u : ℂ => v + u • (Pi.single j 1 : Fin N → ℂ)) (Pi.single j 1) u := fun u => by
      simpa using ((hasDerivAt_id u).smul_const (Pi.single j 1 : Fin N → ℂ)).const_add v
    have d := fun u hu => (ana_103 _ (closed_ball_subset_domain z a1 (n u hu))).differentiableAt.hasFDerivAt.comp_hasDerivAt u (l u)
    have r : 0 < 1 / s.X p := by positivity
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) r (DifferentiableOn.diffContOnCl fun u hu =>
      (d u (by simpa using closure_ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt)
      fun u hu => a3 p z _ (n u (mem_sphere_zero_iff_norm.1 hu).le)
    rw [(d 0 (by simpa using r.le)).deriv, zero_smul, add_zero, div_div_eq_mul_div, div_one, ← pow_succ] at this
    exact this.trans (pow_le_pow_right₀ (by linarith) (by rw [pow_succ]; omega))
theorem low (a : SubspaceDivisorData s 1 e F) (z : p ∈ s.Z) (h : 1 ≤ s.X p ^ 2 ^ e * ‖F p‖) {v : Fin N → ℂ}
    (wed_100 : v ∈ closedBall p (3 / s.X p ^ 2 ^ (e + 3))) : 1 ≤ s.X p ^ 2 ^ (e + 3) * ‖F v‖ := by
  have x := log_product_ratio_le_matrix_bound z
  obtain ⟨Y, hY⟩ : ∃ Y, Y = s.X p ^ 2 ^ e := ⟨_, rfl⟩
  have y : s.X p ≤ Y := hY ▸ le_self_pow₀ (by linarith) (by positivity)
  have h_le_2392 : s.X p ^ 2 ^ (e + 3) = Y ^ 8 := by rw [hY, ← pow_mul, pow_add]; rfl
  have b : ball p (1 / s.X p) ⊆ closedBall p ((1 : ℕ) / s.X p) := by rw [Nat.cast_one]; exact ball_subset_closedBall
  have h_loc_9460 : (32 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le (x.trans y) 5)
  have frame_residual : 0 < Y := by linarith
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ Y ^ 2 := one_le_pow₀ (by linarith)
  rw [h_le_2392] at wed_100 ⊢
  rw [← hY] at h
  have d : dist v p * (Y ^ 3 * 10) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (mem_closedBall.1 wed_100)
    have : dist v p * (Y ^ 3 * 32) ≤ dist v p * (Y ^ 3 * Y ^ 5) := by gcongr
    nlinarith [mul_nonneg (dist_nonneg (x := v) (y := p)) (pow_pos frame_residual 3).le]
  have d0 : 0 ≤ dist v p := dist_nonneg
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * Y) (z := v)
    ((a.ana_103.mono (b.trans (closed_ball_subset_domain z a.1))).differentiableOn) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm, two_mul, hY]
      exact (norm_sub_le _ _).trans (add_le_add (a.2.2 p z w (b hw)) (a.2.2 p z p (mem_closedBall_self (by positivity)))))
    (by rw [mem_ball, lt_div_iff₀ (by linarith)]; nlinarith [mul_nonneg d0 frame_residual.le, mul_le_mul_of_nonneg_left y d0])
  rw [div_div_eq_mul_div, div_one, dist_eq_norm] at this
  have t : ‖F p‖ ≤ ‖F v‖ + ‖F v - F p‖ := by simpa using norm_sub_le (F v) (F v - F p)
  have t2 : Y * ‖F v - F p‖ ≤ Y * (2 * Y * Y * dist v p) := by gcongr; exact this.trans (by gcongr)
  have matrix_submodule_bound_combined : 1 / 2 ≤ Y * ‖F v‖ := by nlinarith [mul_le_mul_of_nonneg_left t frame_residual.le]
  calc (1 : ℝ) ≤ 32 * 1 * (1 / 2) := by norm_num
    _ ≤ Y ^ 5 * Y ^ 2 * (Y * ‖F v‖) := by gcongr
    _ = _ := by ring
end SubspaceDivisorData
section
variable (hF : F ∈ s.𝓗) (a : SubspaceDivisorData s 1 e F) (lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ e * ‖F p‖)
theorem closed_of_homogeneous_reparametrization (z : p ∈ s.Z) : closedBall p (3 / s.X p ^ 2 ^ (e + 3)) ⊆ closedBall p ((1 : ℕ) / s.X p) := by
  have x := log_product_ratio_le_matrix_bound z
  have : s.X p ^ 3 ≤ s.X p ^ 2 ^ (e + 3) := pow_le_pow_right₀ (by linarith) (by have := Nat.lt_two_pow_self (n := e + 3); omega)
  refine closedBall_subset_closedBall ((div_le_div_iff₀ (by positivity) (by linarith)).2 ?_)
  rw [Nat.cast_one]; nlinarith [mul_le_mul x x two_pos.le (by linarith)]
def exists_column_choice_for_det_product : RationalBoxApproximation N := { s with
  U := {v ∈ s.U | F v ≠ 0}
  h := F
  X := fun p => s.X p ^ 2 ^ (e + 3)
  op := a.ana_103.continuousOn.isOpen_inter_preimage s.op isOpen_ne
  ana_103 := fun G h => (s.ana_103 G h).mono fun _ => And.left
  hh := ⟨hF, fun _ => And.right⟩
  block_diagonal_adjoint := fun p z => ⟨(s.block_diagonal_adjoint p z).1.trans (le_self_pow₀ (by linarith [log_product_ratio_le_matrix_bound z]) (by positivity)), fun v wed_100 =>
    ⟨closed_ball_subset_domain z a.1 (closed_of_homogeneous_reparametrization z wed_100), fun n => by have := a.low z (lo p z) wed_100; rw [n] at this; norm_num at this⟩⟩ }
theorem derivation_order_estimate (h : F' ∈ s.𝓗) (a' : SubspaceDivisorData s 1 e F') : SubspaceDivisorData (exists_column_choice_for_det_product hF a lo) 3 0 F' := SubspaceDivisorData.reindex_bounded_family (s := exists_column_choice_for_det_product hF a lo) h fun p z v wed_100 => by
  rw [pow_zero, pow_one]
  exact (a'.2.2 p z v (closed_of_homogeneous_reparametrization (s := s) z wed_100)).trans (ackermann_iterate_bound (s := s) z (Nat.le_add_right e 3))
theorem exists_local_coordinate_inverse : SubspaceDivisorData (exists_column_choice_for_det_product hF a lo) 3 0 fun v => (F v)⁻¹ := ⟨le_rfl, ⟨1, one_mem _, fun v wed_100 => by
  rw [pow_zero, pow_one]; exact inv_mul_cancel₀ wed_100.2⟩, fun p z v wed_100 => by
    rw [norm_inv, pow_zero, pow_one, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (((exists_column_choice_for_det_product hF a lo).block_diagonal_adjoint p z).2 wed_100).2)]
    exact a.low z (lo p z) wed_100⟩
end
namespace complex_matrix_function_condition
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ}
theorem mono (a : complex_matrix_function_condition s m e A) (l : m' ≤ m) (l' : e ≤ e') : complex_matrix_function_condition s m' e' A := fun i j => (a i j).mono l l'
theorem congr (a : complex_matrix_function_condition s m e A) (h : ∀ v ∈ s.U, A' v = A v) : complex_matrix_function_condition s m e A' := fun i j => (a i j).congr fun v wed_100 => by rw [h v wed_100]
theorem const {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b ^ 2 ^ e) : complex_matrix_function_condition s m e fun _ => M := fun i j => .const l (h i j)
theorem trdeg_of_independent_coordinate_polynomials (a : complex_matrix_function_condition s m e A) : complex_matrix_function_condition s m e fun v => (A v)ᵀ := fun i j => a j i
theorem add (a : complex_matrix_function_condition s m e A) (a' : complex_matrix_function_condition s m e' A') : complex_matrix_function_condition s m (e + e' + 1) fun v => A v + A' v := fun i j => (a i j).add (a' i j)
theorem cont_diff_at_smul_fderiv_apply (a : complex_matrix_function_condition s m e A) {c : ℂ} (h : ‖c‖ ≤ 2) : complex_matrix_function_condition s m (e + 1) fun v => c • A v := fun i j => (a i j).cont_diff_at_smul_fderiv_apply h
theorem mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : complex_matrix_function_condition s m e A) (a' : complex_matrix_function_condition s m e' B) (l : m ≤ 3)
    (c : Fintype.card κ ≤ s.b) : complex_matrix_function_condition s m (e + e' + 2) fun v => A v * B v := fun i j =>
  .pol_100 _ l (c.trans (SubspaceDivisorData.signed_level_set_estimate _)) fun k => (a i k).mul (a' k j)
theorem tendsto_of_flat_valuation_transfer [DecidableEq ι] (l : m ≤ 3) : complex_matrix_function_condition s m 0 fun _ => (1 : Matrix ι ι ℂ) := const l fun i j => by
  have := s.blm_100
  rw [one_apply]; split_ifs <;> simp; omega
theorem det [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : complex_matrix_function_condition s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    SubspaceDivisorData s m (e + s.b + 2) fun v => (A v).det := by
  refine (SubspaceDivisorData.pol_100 Finset.univ l ?_ fun σ : Equiv.Perm ι => ((SubspaceDivisorData.witt_filtration_finset_prod Finset.univ l fun i => a (σ i) i).mono le_rfl
    (Nat.add_le_add_left c e)).cont_diff_at_smul_fderiv_apply (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)) ?_).congr fun v _ => det_apply' _
  · rw [Finset.card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (Nat.factorial_le_pow _)).trans (Nat.pow_le_pow_right (by have := s.blm_100; omega)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))))
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem exists_spanning_families_of_power_bound [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : complex_matrix_function_condition s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    complex_matrix_function_condition s m (e + s.b + 2) fun v => (A v).adjugate := fun i j =>
  (det (A := fun v => (A v).updateRow j (Pi.single i 1)) (fun r k => by
    by_cases h : r = j
    · exact ((tendsto_of_flat_valuation_transfer l i k).mono le_rfl e.zero_le).congr fun v _ => by simp [h, Pi.single_apply, one_apply, eq_comm]
    · exact (a r k).congr fun v _ => by simp [updateRow_ne h]) l c).congr fun v _ => adjugate_apply _ _ _
theorem exists_independent_test_columns {B : (Fin N → ℂ) → Matrix ι μ ℂ} (a : complex_matrix_function_condition s m e A) (a' : complex_matrix_function_condition s m e B) : complex_matrix_function_condition s m e fun v => fromCols (A v) (B v) :=
  fun i j => j.rec (a i) (a' i)
end complex_matrix_function_condition

def matrix_family_regular_at (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v : Fin N → ℂ) : Prop := ∀ i j, DifferentiableAt ℂ (A · i j) v
def matrix_directional_derivative (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v d : Fin N → ℂ) : Matrix ι κ ℂ := .of fun i j => fderiv ℂ (A · i j) v d
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ} {v d : Fin N → ℂ}
theorem complex_matrix_function_condition.mollify_support_and_fderiv (a : complex_matrix_function_condition s m e A) (h : v ∈ s.U) : matrix_family_regular_at A v := fun i j => ((a i j).ana_103 v h).differentiableAt
theorem matrix_family_regular_at.const (M : Matrix ι κ ℂ) : matrix_family_regular_at (fun _ => M) v := fun _ _ => differentiableAt_const _
theorem directional_derivative_const (M : Matrix ι κ ℂ) : matrix_directional_derivative (fun _ => M) v d = 0 := by ext i j; simp [matrix_directional_derivative]
theorem directional_derivative_congr_2 (h : ∀ᶠ w in 𝓝 v, A w = A' w) : matrix_directional_derivative A v d = matrix_directional_derivative A' v d := by
  ext i j; exact congrArg (· d) (EventuallyEq.fderiv_eq (𝕜 := ℂ) (h.mono fun w k => congrFun (congrFun k i) j))
theorem matrix_family_regular_at.mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : matrix_family_regular_at A v) (b : matrix_family_regular_at B v) :
    matrix_family_regular_at (fun w => A w * B w) v ∧ matrix_directional_derivative (fun w => A w * B w) v d = matrix_directional_derivative A v d * B v + A v * matrix_directional_derivative B v d := by
  have h := fun i j => HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (a i k).hasFDerivAt.fun_mul (b k j).hasFDerivAt
  refine ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => (congrArg (· d) (h i j).fderiv).trans ?_⟩
  simp [matrix_directional_derivative, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem directional_derivative_comp_1 {f : (Fin N → ℂ) → Fin N → ℂ} (a : matrix_family_regular_at A (f v)) (h : DifferentiableAt ℂ f v) :
    matrix_directional_derivative (fun w => A (f w)) v d = matrix_directional_derivative A (f v) (fderiv ℂ f v d) :=
  Matrix.ext fun i j => congrArg (· d) (fderiv_fun_comp v (a i j) h)
theorem apply_eq_sum_single (F : (Fin N → ℂ) → ℂ) : fderiv ℂ F v d = ∑ p, d p * fderiv ℂ F v (Pi.single p 1) := by
  conv_lhs => rw [pi_eq_sum_univ' d, map_sum]
  simp
theorem complex_matrix_function_condition.aev_100 {J : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (a : complex_matrix_function_condition s (m + 1) e A) (b : complex_matrix_function_condition s m e' J) (l : m ≤ 3) (c : N ≤ s.b)
    (r : Fin N) : complex_matrix_function_condition s m (e' + e + 3) fun v => matrix_directional_derivative A v ((J v)ᵀ r) := fun i j =>
  (SubspaceDivisorData.pol_100 Finset.univ l (by simpa using c.trans (SubspaceDivisorData.signed_level_set_estimate _)) fun p => (b p r).mul ((a i j).aev_100 p)).congr fun v _ => apply_eq_sum_single _

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
