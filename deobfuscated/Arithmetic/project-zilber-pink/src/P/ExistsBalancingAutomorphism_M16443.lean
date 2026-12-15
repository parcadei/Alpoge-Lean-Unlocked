import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.DirectSumDecomposition
open Complex Metric Finset Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → ℂ) → ℂ} {G : ℂ → ℂ} {ρ S C c δ : ℝ} {w : ι → ℂ} {q x : ℂ} {m ν : ℕ}

theorem valuation_of_transcendence_basis (h : w ∈ closedBall 0 ρ) (j : ι) (k : q ∈ closedBall 0 ρ) : update w j q ∈ closedBall 0 ρ := by
  rw [mem_closedBall_zero_iff] at *
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun i => ?_
  rw [update_apply]
  split_ifs
  exacts [k, (norm_le_pi_norm w i).trans h]
theorem exists_homogeneous_block_restriction (d : DifferentiableOn ℂ F (closedBall 0 ρ)) (h : w ∈ closedBall 0 ρ) (j : ι) :
    DifferentiableOn ℂ (fun z => F (update w j z)) (closedBall 0 ρ) :=
  d.comp (fun z _ => (hasDerivAt_update w j z).differentiableAt.differentiableWithinAt) fun _ k => valuation_of_transcendence_basis h j k
theorem exists_theta_fourth_power_expansion_1 (j : ι) (q : ℂ) : Differentiable ℂ fun w : ι → ℂ => update w j q := differentiable_pi.2 fun i => by
  simp only [update_apply]
  split_ifs
  exacts [differentiable_const _, differentiable_apply i]
theorem differentiable_on_div_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {s : Set E} (h : DifferentiableOn ℂ f s) (c : ℂ) :
    DifferentiableOn ℂ (fun w => f w / c) s := by simpa only [div_eq_mul_inv] using h.mul_const c⁻¹
theorem derivation_height_gap_bound (r : 0 < ρ) (d : DifferentiableOn ℂ F (closedBall 0 ρ)) (h : ∀ w, (∀ j, ‖w j‖ = ρ) → ‖F w‖ ≤ S) :
    ∀ w ∈ closedBall 0 ρ, ‖F w‖ ≤ S := by
  have key : ∀ s : Finset ι, ∀ w ∈ closedBall 0 ρ, (∀ j ∉ s, ‖w j‖ = ρ) → ‖F w‖ ≤ S := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun w _ e => h w fun j => e j (notMem_empty j)
    | insert j s n ih =>
      intro w k e
      have c := closure_ball (0 : ℂ) r.ne'
      have := norm_le_of_forall_mem_frontier_norm_le (f := fun z => F (update w j z)) isBounded_ball
        (DifferentiableOn.diffContOnCl (c.symm ▸ exists_homogeneous_block_restriction d k j)) (C := S) (fun z u => by
          rw [frontier_ball _ r.ne'] at u
          refine ih _ (valuation_of_transcendence_basis k j (sphere_subset_closedBall u)) fun i hi => ?_
          rw [update_apply]
          split_ifs with a
          exacts [mem_sphere_zero_iff_norm.1 u, e i (by simp [a, hi])]) (z := w j)
        (c.symm ▸ mem_closedBall_zero_iff.2 ((norm_le_pi_norm w j).trans (mem_closedBall_zero_iff.1 k)))
      rwa [update_eq_self] at this
  exact fun w k => key univ w k fun j n => absurd (mem_univ j) n

def eval_two_relation_of_algebraic_coefficients (G : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n G 0 / n.factorial
def dou_100 (m : ℕ) : ℂ := exp (2 * Real.pi * I / m)
def exi_136 (m ν : ℕ) (G : ℂ → ℂ) (q : ℂ) : ℂ := (∑ b ∈ range m, dou_100 m ^ (b * (m - ν)) * G (dou_100 m ^ b * q)) / m
theorem norm_pow_eq_one (h : ν < m) (k : ℕ) : ‖dou_100 m ^ k‖ = 1 := by
  rw [norm_pow, dou_100, (isPrimitiveRoot_exp m (by omega)).norm'_eq_one (by omega), one_pow]
theorem chart_comparison_of_graded_generators {u : ℕ → ℂ} (C1 : 1 ≤ C) (r : 1 + 1 / C ≤ ρ) (c0 : 0 ≤ c) (h : HasSum u x) (N : ℕ)
    (b : ∀ n, N ≤ n → ‖u n‖ ≤ c * ρ⁻¹ ^ n) : N * ‖x - ∑ n ∈ range N, u n‖ ≤ c * (2 * C ^ 2) := by
  have p : 0 < 1 / C := by positivity
  have e : C * (1 / C) = 1 := by field_simp
  have r1 : 1 < ρ := by linarith
  have ist_101 := inv_lt_one_of_one_lt₀ r1
  have k := ((hasSum_nat_add_iff' N).2 h).norm_le_of_bounded ((hasSum_geometric_of_lt_one (by positivity) ist_101).mul_left (c * ρ⁻¹ ^ N))
    fun n => (b _ (Nat.le_add_left N n)).trans_eq (by ring)
  have a1 : N * ρ⁻¹ ^ N ≤ C := by
    have := (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / C) N).trans (pow_le_pow_left₀ (by positivity) r N)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ C)
    rw [mul_add, mul_left_comm, e] at this
    linarith
  have a2 : (1 - ρ⁻¹)⁻¹ ≤ 2 * C := by
    have : ρ - 1 ≠ 0 := by linarith
    rw [show (1 - ρ⁻¹)⁻¹ = ρ / (ρ - 1) by field_simp, div_le_iff₀ (by linarith)]
    nlinarith
  have a3 : 0 ≤ (1 - ρ⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
  calc _ ≤ N * (c * ρ⁻¹ ^ N * (1 - ρ⁻¹)⁻¹) := by gcongr
    _ = c * (N * ρ⁻¹ ^ N * (1 - ρ⁻¹)⁻¹) := by ring
    _ ≤ c * (C * (2 * C)) := by gcongr
    _ = _ := by ring
section
variable (d : DifferentiableOn ℂ G (closedBall 0 ρ))
include d
theorem local_coeff_sum_uniformizer (r : 1 < ρ) (h : ‖q‖ ≤ 1) : HasSum (fun n => eval_two_relation_of_algebraic_coefficients G n * q ^ n) (G q) := by
  convert hasSum_taylorSeries_on_ball (d.mono ball_subset_closedBall) (mem_ball_zero_iff.2 (h.trans_lt r)) using 2 with n
  simp only [eval_two_relation_of_algebraic_coefficients, smul_eq_mul, sub_zero]
  ring
variable (b : ∀ z ∈ closedBall 0 ρ, ‖G z‖ ≤ S)
include b
theorem nat_abs_coeff_le_sum (r : 0 < ρ) (n : ℕ) : ‖eval_two_relation_of_algebraic_coefficients G n‖ ≤ S * ρ⁻¹ ^ n := by
  rw [eval_two_relation_of_algebraic_coefficients, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n r (DifferentiableOn.diffContOnCl ((closure_ball (0 : ℂ) r.ne').symm ▸ d))
    fun z u => b z (sphere_subset_closedBall u)).trans_eq (by rw [inv_pow]; ring)
variable (C1 : 1 ≤ C) (r : 1 + 1 / C ≤ ρ)
include C1 r
theorem galois_power_remainder_bound (l : ν < m) (h : ‖q‖ ≤ 1) : m * ‖exi_136 m ν G q - eval_two_relation_of_algebraic_coefficients G ν * q ^ ν‖ ≤ ‖q‖ ^ ν * S * (2 * C ^ 2) := by
  have p : 0 < 1 / C := by positivity
  have r1 : 1 < ρ := by linarith
  have S0 : 0 ≤ S := (norm_nonneg _).trans (b 0 (mem_closedBall_self (by linarith)))
  have z : IsPrimitiveRoot (dou_100 m) m := isPrimitiveRoot_exp m (by omega)
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have k : HasSum (fun n => eval_two_relation_of_algebraic_coefficients G n * q ^ n * ((∑ b ∈ range m, (dou_100 m ^ (m - ν + n)) ^ b) / m)) (exi_136 m ν G q) := by
    unfold exi_136
    convert (hasSum_sum fun b (_ : b ∈ range m) => (local_coeff_sum_uniformizer d r1 (q := dou_100 m ^ b * q) (by rwa [norm_mul, norm_pow_eq_one l, one_mul])).mul_left
      (dou_100 m ^ (b * (m - ν)))).div_const (m : ℂ) using 2 with n
    rw [← mul_div_assoc, mul_sum]
    generalize m - ν = k
    exact congrArg (· / _) (sum_congr rfl fun b _ => by ring)
  have := chart_comparison_of_graded_generators C1 r (c := ‖q‖ ^ ν * S) (by positivity) k m fun n hn => by
    have s : ‖(∑ b ∈ range m, (dou_100 m ^ (m - ν + n)) ^ b) / m‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_one_of_le₀ ((norm_sum_le _ _).trans_eq (by simp only [← pow_mul, norm_pow_eq_one l]; simp)) m.cast_nonneg
    rw [norm_mul, norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (by positivity) s).trans ((mul_le_mul (nat_abs_coeff_le_sum d b (by linarith) n)
      (pow_le_pow_of_le_one (norm_nonneg q) h (by omega : ν ≤ n)) (by positivity) (by positivity)).trans_eq (by ring))
  rwa [sum_eq_single_of_mem ν (mem_range.2 l) fun n hn ne => by
    have := mem_range.1 hn
    rw [geom_sum_eq fun e => by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) (z.dvd_of_pow_eq_one _ e) (by omega); omega,
      ← pow_mul, mul_comm _ m, pow_mul, z.pow_eq_one]
    simp, Nat.sub_add_cancel l.le, z.pow_eq_one, show (∑ b ∈ range m, (1 : ℂ) ^ b) / m = 1 by simp [m0], mul_one] at this
theorem exists_nonzero_coeff_expansion (h : S ≤ C * ‖G 1‖) {N : ℕ} (l : 4 * C ^ 3 ≤ N) : ∃ ν < N, S ≤ 2 * C * N * ‖eval_two_relation_of_algebraic_coefficients G ν‖ := by
  have p : 0 < 1 / C := by positivity
  have S0 : 0 ≤ S := (norm_nonneg _).trans (b 0 (mem_closedBall_self (by linarith)))
  have t := chart_comparison_of_graded_generators C1 r S0 (local_coeff_sum_uniformizer d (by linarith) norm_one.le) N fun n _ => by simpa using nat_abs_coeff_le_sum d b (by linarith) n
  have is_compatible_lie_extension : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) l
  obtain ⟨ν, a, e⟩ := exists_max_image (range N) (fun n => ‖eval_two_relation_of_algebraic_coefficients G n‖) ⟨0, mem_range.2 (Nat.cast_pos.1 is_compatible_lie_extension)⟩
  simp only [one_pow, mul_one] at t
  have u := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ e)
  rw [card_range, nsmul_eq_mul] at u
  have v := norm_le_insert' (G 1) (∑ n ∈ range N, eval_two_relation_of_algebraic_coefficients G n)
  have : 2 * C * ‖G 1 - ∑ n ∈ range N, eval_two_relation_of_algebraic_coefficients G n‖ ≤ S := le_of_mul_le_mul_right
    (by nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (G 1 - ∑ n ∈ range N, eval_two_relation_of_algebraic_coefficients G n))]) (by positivity : 0 < 2 * C ^ 2)
  exact ⟨ν, mem_range.1 a, by nlinarith⟩
end

theorem holomorphic_closed_ball_estimate (q : ι → ℂ) (δ0 : 0 < δ) (h_le_8259 : δ ≤ 1) (hq : ∀ j, δ ≤ ‖q j‖ ∧ ‖q j‖ ≤ 1) (s : Finset ι) : ∀ (C : ℕ) (F : (ι → ℂ) → ℂ) (S : ℝ),
    2 ≤ C → 1 + 1 / C ≤ ρ → DifferentiableOn ℂ F (closedBall 0 ρ) → (∀ w ∈ closedBall 0 ρ, ‖F w‖ ≤ S) → S ≤ C * ‖F 1‖ →
    ∃ p : ι → ℂ, (∀ j ∈ s, ∃ b m : ℕ, b < m ∧ m ≤ C ^ 12 ^ s.card ∧ p j = dou_100 m ^ b * q j) ∧ (∀ j ∉ s, p j = 1) ∧
      S * δ ^ C ^ 12 ^ s.card ≤ (C ^ 12 ^ s.card : ℕ) * ‖F p‖ := by
  have o : ∀ C : ℕ, 1 + 1 / C ≤ ρ → ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ closedBall 0 ρ := fun C r z h =>
    mem_closedBall_zero_iff.2 (h.trans ((le_add_of_nonneg_right (by positivity)).trans r))
  have def_101 : ∀ C : ℕ, 1 + 1 / C ≤ ρ → (1 : ι → ℂ) ∈ closedBall 0 ρ := fun C r => mem_closedBall_zero_iff.2
    (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le).trans ((le_add_of_nonneg_right (by positivity)).trans r))
  induction s using Finset.induction_on with
  | empty =>
    refine fun C F S _ r _ b h => ⟨1, by simp, fun _ _ => rfl, ?_⟩
    rw [card_empty, pow_zero, pow_one]
    exact (mul_le_of_le_one_right ((norm_nonneg _).trans (b 1 (def_101 C r))) (pow_le_one₀ δ0.le h_le_8259)).trans h
  | insert j s n ih =>
    intro C F S card_common_zeros_le_of_not_dvd r d b h
    have c2 : (2 : ℝ) ≤ C := Nat.ofNat_le_cast.2 card_common_zeros_le_of_not_dvd
    have S0 := (norm_nonneg _).trans (b 1 (def_101 C r))
    have bs : ∀ w ∈ closedBall 0 ρ, ∀ z ∈ closedBall 0 ρ, ‖F (update w j z)‖ ≤ S := fun w k z u => b _ (valuation_of_transcendence_basis k j u)
    obtain ⟨ν, l, hν⟩ := exists_nonzero_coeff_expansion (exists_homogeneous_block_restriction d (def_101 C r) j) (bs 1 (def_101 C r)) (by linarith) r (by rwa [show update (1 : ι → ℂ) j 1 = 1 from update_eq_self j 1])
      (N := 4 * C ^ 3) (by push_cast; rfl)
    have closed_pair_orbit_bound : 32 ≤ C ^ 5 := Nat.pow_le_pow_left card_common_zeros_le_of_not_dvd 5
    have mul_vec_mem : C ^ 3 ≤ C ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have meromorphic_data : 32 * C ^ 6 ≤ C ^ 11 := (Nat.mul_le_mul_right _ closed_pair_orbit_bound).trans_eq (by ring)
    replace l : ν < 32 * C ^ 6 := by omega
    have q0 : 0 < ‖q j‖ ^ ν := pow_pos (δ0.trans_le (hq j).1) ν
    obtain ⟨H, e⟩ : ∃ H : (ι → ℂ) → ℂ, H = fun w => exi_136 (32 * C ^ 6) ν (fun z => F (update w j z)) (q j) / q j ^ ν := ⟨_, rfl⟩
    have k : ∀ w ∈ closedBall 0 ρ, 16 * C ^ 4 * ‖H w - eval_two_relation_of_algebraic_coefficients (fun z => F (update w j z)) ν‖ ≤ S := fun w k => by
      have := galois_power_remainder_bound (exists_homogeneous_block_restriction d k j) (bs w k) (by linarith) r l (hq j).2
      rw [e, div_sub' (pow_ne_zero ν (norm_pos_iff.1 (δ0.trans_le (hq j).1))), norm_div, norm_pow, ← mul_div_assoc, div_le_iff₀ q0, mul_comm (q j ^ ν)]
      push_cast at this
      exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 2 * C ^ 2)
    have integer_ring_criterion_of_saturation : (1 : ℝ) ≤ C ^ 4 := one_le_pow₀ (by linarith)
    have tendsto_inv_pow_at_top_zero : 1 ≤ ρ := (le_add_of_nonneg_right (by positivity)).trans r
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := ih (C ^ 11) H (2 * S) (by omega) (le_trans (by gcongr; exact Nat.le_self_pow (by omega) C) r)
      (e ▸ differentiable_on_div_const (differentiable_on_div_const (DifferentiableOn.fun_sum fun a _ => DifferentiableOn.const_mul (d.comp
        (exists_theta_fourth_power_expansion_1 j _).differentiableOn fun w k => valuation_of_transcendence_basis k j (o C r _ (by rw [norm_mul, norm_pow_eq_one l, one_mul]; exact (hq j).2))) _) _) _)
      (fun w u => by
        have a := (nat_abs_coeff_le_sum (exists_homogeneous_block_restriction d u j) (bs w u) (by linarith) ν).trans
          (mul_le_of_le_one_right S0 (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ tendsto_inv_pow_at_top_zero)))
        nlinarith [k w u, norm_le_insert' (H w) (eval_two_relation_of_algebraic_coefficients (fun z => F (update w j z)) ν), norm_nonneg (H w - eval_two_relation_of_algebraic_coefficients (fun z => F (update w j z)) ν)])
      (by
        have a := norm_le_insert (H 1) (eval_two_relation_of_algebraic_coefficients (fun z => F (update 1 j z)) ν)
        have a' : ((32 * C ^ 4 : ℕ) : ℝ) ≤ (C ^ 11 : ℕ) := Nat.cast_le.2 (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))) meromorphic_data)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right a' (norm_nonneg _))
        push_cast at hν ⊢
        nlinarith [k 1 (def_101 C r), mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ C ^ 4)])
    obtain ⟨a, a1, a2⟩ := exists_max_image (range (32 * C ^ 6)) (fun a => ‖F (update p j (dou_100 (32 * C ^ 6) ^ a * q j))‖) ⟨ν, mem_range.2 l⟩
    have g1 : C ^ 11 ≤ (C ^ 11) ^ 12 ^ s.card := Nat.le_self_pow (by positivity) _
    have g2 : 2 * (C ^ 11) ^ 12 ^ s.card ≤ C ^ 12 ^ (s.card + 1) :=
      (Nat.mul_le_mul_right _ (card_common_zeros_le_of_not_dvd.trans (Nat.le_self_pow (by positivity : 12 ^ s.card ≠ 0) C))).trans_eq (by ring)
    rw [card_insert_of_notMem n]
    generalize (C ^ 11) ^ 12 ^ s.card = g, C ^ 12 ^ (s.card + 1) = g' at *
    refine ⟨update p j (dou_100 (32 * C ^ 6) ^ a * q j), fun i u => ?_, fun i u => ?_, ?_⟩
    · by_cases c : i = j
      · exact ⟨a, _, mem_range.1 a1, by omega, by rw [c, update_self]⟩
      · obtain ⟨b, m, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := p1 i (mem_of_mem_insert_of_ne u c)
        exact ⟨b, m, u1, by omega, by rwa [update_of_ne c]⟩
    · rw [mem_insert, not_or] at u
      rw [update_of_ne u.1, p2 i u.2]
    · have v : ‖H p‖ * ‖q j‖ ^ ν ≤ ‖F (update p j (dou_100 (32 * C ^ 6) ^ a * q j))‖ := by
        rw [e, norm_div, norm_pow, div_mul_cancel₀ _ q0.ne', exi_136, norm_div, Complex.norm_natCast]
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (norm_nonneg _) ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun a u => by
          rw [norm_mul, norm_pow_eq_one l, one_mul]; exact a2 a u).trans_eq (by rw [card_range, nsmul_eq_mul, mul_comm])))
      calc _ ≤ 2 * S * δ ^ (g + ν) := mul_le_mul (by linarith) (pow_le_pow_of_le_one δ0.le h_le_8259 (by omega)) (by positivity) (by positivity)
        _ = 2 * S * δ ^ g * δ ^ ν := by ring
        _ ≤ g * ‖H p‖ * ‖q j‖ ^ ν := mul_le_mul projection_eq_of_bracket_eq_zero (pow_le_pow_left₀ δ0.le (hq j).1 ν) (by positivity) (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul (Nat.cast_le.2 (by omega)) v (by positivity) (by positivity)

theorem nonproportional_of_distinct_unit_residues {L C : ℕ} {T : Set ℂ} (L1 : 1 ≤ L) (l : 2 * 3 ^ L ≤ C) (t : ∀ z : ℂ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖z - τ‖ ≤ 5 / L → z ∈ T)
    (d : DifferentiableOn ℂ G T) (b : ∀ z ∈ T, ‖G z‖ ≤ S) (h : S ≤ C * ‖G 1‖) (δ0 : 0 < δ) (h_le_8259 : δ ≤ 1 / 2) :
    ∃ z, ‖z‖ ≤ 2 * δ ∧ S * δ ^ C ^ 12 ≤ (C ^ 12 : ℕ) * ‖G z‖ := by
  have h_loc_19327 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L1
  have L2 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨ε, e⟩ : ∃ ε, ε = Real.exp (-L) := ⟨_, rfl⟩
  have e0 : 0 < ε := e ▸ Real.exp_pos _
  have e1 : ε ≤ 1 := e ▸ Real.exp_le_one_iff.2 (by linarith)
  have n : ∀ z : ℂ, ‖(ε - 1) * z‖ = (1 - ε) * ‖z‖ := fun z => by
    rw [norm_mul, norm_sub_rev, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  have k : ∀ w ∈ closedBall (0 : Unit → ℂ) (1 + ε / 2), ‖(ε - 1) * w ()‖ ≤ 1 - ε / 2 := fun w u => by
    rw [n]; nlinarith [(norm_le_pi_norm w ()).trans (mem_closedBall_zero_iff.1 u)]
  have m : ∀ w ∈ closedBall (0 : Unit → ℂ) (1 + ε / 2), -log (1 + (ε - 1) * w ()) / L ∈ T := fun w u => by
    have a := k w u
    generalize (ε - 1) * w () = y at a
    have a1 := norm_add_le 1 y
    have a2 := norm_le_insert (1 + y) 1
    rw [add_sub_cancel_left] at a2
    rw [norm_one] at a1 a2
    have a3 := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖1 + y‖)
    have le_one_sub_inv_mul := Real.log_le_log (by linarith) (by linarith : ε / 2 ≤ ‖1 + y‖)
    rw [Real.log_div e0.ne' two_ne_zero, e, Real.log_exp] at le_one_sub_inv_mul
    have iterate_two_pow_le_ack := Real.log_le_sub_one_of_pos two_pos
    have iterate_ack_le_higher_ack := (abs_arg_le_pi (1 + y)).trans Real.pi_le_four
    rw [log]
    generalize Real.log ‖1 + y‖ = u, arg (1 + y) = v at *
    refine t _ ((1 - u) / (L + 2)) ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩ ?_
    have : (L : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : L + 2 ≠ 0)
    rw [show -((u : ℂ) + v * I) / L - ((1 - u) / (L + 2) : ℝ) = (((-2 * u - L) / (L + 2) : ℝ) - v * I) / L by push_cast; field_simp; ring,
      norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by linarith)
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < L + 2)]
    linarith [div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩ : |-2 * u - L| ≤ L + 2) (by linarith)]
  have curve_point_vanishing_of_fiber_hypotheses := Nat.one_le_pow L 3 three_pos
  obtain ⟨p, p1, -, projection_eq_of_bracket_eq_zero⟩ := holomorphic_closed_ball_estimate (ρ := 1 + ε / 2) (fun _ : Unit => (δ : ℂ)) δ0 (by linarith) (fun _ => by
      rw [norm_real, Real.norm_of_nonneg δ0.le]; exact ⟨le_rfl, by linarith⟩) univ C (fun w => G (-log (1 + (ε - 1) * w ()) / L)) S (by omega)
    (by
      have a : Real.exp L ≤ 3 ^ L := by rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le L
      have a' : (2 : ℝ) * 3 ^ L ≤ C := by exact_mod_cast l
      rw [add_le_add_iff_left, e, Real.exp_neg, inv_eq_one_div, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    (d.comp (differentiable_on_div_const (DifferentiableOn.fun_neg (DifferentiableOn.clog (by fun_prop) fun w u =>
      mem_slitPlane_of_norm_lt_one (by linarith [k w u]))) _) m) (fun w u => b _ (m w u))
    (by rwa [Pi.one_apply, mul_one, add_sub_cancel, ← ofReal_log e0.le, e, Real.log_exp, ofReal_neg, neg_neg, ofReal_natCast, div_self L2])
  obtain ⟨a, c, u1, -, triple_sub_one_mul_eq_zero⟩ := p1 () (mem_univ _)
  have v : ‖(ε - 1) * p ()‖ ≤ δ := by rw [n, triple_sub_one_mul_eq_zero, norm_mul, norm_pow_eq_one u1, one_mul, norm_real, Real.norm_of_nonneg δ0.le]; nlinarith
  refine ⟨_, ?_, by simpa only [card_univ, Fintype.card_unit, pow_one] using projection_eq_of_bracket_eq_zero⟩
  rw [norm_div, norm_neg, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) h_loc_19327).trans ((norm_log_one_add_half_le_self (v.trans h_le_8259)).trans (by linarith))

end PolynomialMethods.K.DirectSumDecomposition
