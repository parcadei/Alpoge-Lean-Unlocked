module
public import P.TruncIndexLe_M25208
public import P.AuxiliarySizeBounds_M63914
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsResidueCoordinateApproximation_M26297
public import P.ExistsCommonCoordinateIndexing_M37703

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

def insert_pivot_index (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def chain_weight_family {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} (t : Tow_100 g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.insert_pivot_index k α)).concatenate_intervals

def left_split_coordinates (k : ℕ) (v : characteristic_locus → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → characteristic_locus → ℤ :=
  fun α => α.elim v fun β => L.integral_coordinate_family k (L.insert_pivot_index k (some β))

def right_split_coordinates (c : ℤ) (k : ℕ) (v : characteristic_locus → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → characteristic_locus → ℤ :=
  fun α => α.elim v fun β => L.integral_prime_coordinate c k (L.insert_pivot_index k (some β))


private theorem split_residue_residual (k : ℕ) (hk : k < L.n) (v : characteristic_locus → ℤ) :
    L.left_split_coordinates k v = fun α => α.elim v fun β => exists_uniform_adjoint_residual_bound (ArithmeticGaloisAction_1.split_residue_coordinates L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (ArithmeticGaloisAction_1.integral_coordinate_skip_index L k hk (.inl a)).symm
  · exact (ArithmeticGaloisAction_1.integral_coordinate_skip_index L k hk (.inr b)).symm

private theorem shifted_split_residue_residual {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : characteristic_locus → ℤ) :
    L.right_split_coordinates c k v = fun α => α.elim v fun β => exists_uniform_adjoint_residual_bound (ArithmeticGaloisAction_1.split_integral_residue_coordinates L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (ArithmeticGaloisAction_1.prime_coordinate_skip_index L hc k hk (.inl a)).symm
  · exact (ArithmeticGaloisAction_1.prime_coordinate_skip_index L hc k hk (.inr b)).symm

theorem exists_chain_approximation_exponent (hR : galois_number_field_condition_4) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (Lp : ℕ) (t : Tow_100 g Lp)
    (L : PrimeBoundParameters) (G₀ e₀ ε₀ : ℝ), L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.galois_approximation_condition sc (L.chain_weight_family t k) (L.left_split_coordinates k (exists_uniform_adjoint_residual_bound (L.X k))) x →
      w.galois_approximation_condition sc (L.chain_weight_family t k) (L.left_split_coordinates k (L.exi_138 k)) x' →
      dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.galois_approximation_condition sc (L.chain_weight_family t k) (L.right_split_coordinates c' k (exists_uniform_adjoint_residual_bound (L.X k))) x →
      w.galois_approximation_condition sc (L.chain_weight_family t k) (L.right_split_coordinates c' k (L.small (L.witt_root_polynomial_bounds c') k)) x' →
      dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := ArithmeticGaloisAction_1.prime_pow_ne_zero_2 L
  have hτ := sc.tau_pos
  have hT := sc.hundred_le_thirtieth_power
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, level_ne_one, exc_100⟩ := t.exists_truncation_increment_interval (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants)) = L.n - k - 1 := by simp only [insert_pivot_index, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.insert_pivot_index k none)).f i =
      (t.trunc (L.n - L.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants)))).f i + 1 := by
    rw [e1]
    exact level_ne_one
  have exists_norm_reduction : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.insert_pivot_index k none)).f i =
      (t.trunc (L.n - L.insert_pivot_index k (some (.inr eventually_eq_of_equal_invariants)))).f i := by
    rw [e1]
    exact exc_100
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.insert_pivot_index k α)).f i ≤ sc.n :=
    fun α i => (t.trunc_index_le _ i).trans ((Nat.sub_le _ _).trans hF.scale_error_le_fourth_pow)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have hei_109 : (Fintype.card ((ArithmeticGaloisAction_1.split_index_type L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (ArithmeticGaloisAction_1.card_split_index_le L k)).trans (ArithmeticGaloisAction_1.prime_power_le_exp L hF (by nlinarith))
  have h_loc_13721 : (Fintype.card ((ArithmeticGaloisAction_1.split_fiber_type L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (ArithmeticGaloisAction_1.card_split_fiber_le L k)).trans (ArithmeticGaloisAction_1.prime_power_le_exp L hF (by nlinarith))
  have hN : ((L.MonotoneOrbitBounds k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (ArithmeticGaloisAction_1.scale_le_prime_power L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.residue_eq_2; omega)
      (by omega)).2
  have h_lt_332 : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.residue_condition
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have rat_norm_inv_two_le_one : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have hle_124 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have h_loc_24386 : ∀ Y : characteristic_locus → ℤ, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (L.X k) ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h => h (by simp)]
    linarith
  have h_loc_23196 : ∀ a : Fin k, observable_relation (L.X a) ((ArithmeticGaloisAction_1.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have h_loc_24363 : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.MonotoneOrbitBounds a : ℕ) : ℝ) ∧
      ((L.MonotoneOrbitBounds a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact ArithmeticGaloisAction_1.scale_le_prime_power L hF (by have := L.residue_eq_2; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := ArithmeticGaloisAction_1.split_coordinate_depth_ne_zero L k
    rw [dist_comm]
    refine H w sc g hF.log_terms_le_fractional_powers L.q₀ hF.modulus_le_two_mul_pow (Fin k) (Fin (L.n - k)) eventually_eq_of_equal_invariants hcard
      (fun α => t.trunc (L.n - L.insert_pivot_index k α)) (fun _ _ => rfl) hf l Lp hw1 exists_norm_reduction hF.weight_sequence_bounds
      (L.MonotoneOrbitBounds k) ((ArithmeticGaloisAction_1.split_index_type L k)) ((ArithmeticGaloisAction_1.split_fiber_type L k)) (L.X k) ((ArithmeticGaloisAction_1.low L k)) ((ArithmeticGaloisAction_1.high L k)) hei_109 h_loc_13721 ((ArithmeticGaloisAction_1.uniformization_extend_coordinate L k hk))
      ((ArithmeticGaloisAction_1.split_coordinate_depth L k)) ((ArithmeticGaloisAction_1.split_residue_coordinates L k)) ?_ h_loc_23196 ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ hle_124 ?_ (exists_uniform_adjoint_residual_bound (L.X k)) (L.exi_138 k)
      (ArithmeticGaloisAction_1.loc_adjoint_residual (ArithmeticGaloisAction_1.uniformization_of_lt L hk)) ?_ (h_loc_24386 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact ArithmeticGaloisAction_1.uniformization_of_lt L (by have := a.2; omega)
      · exact L.uniform_basis_coordinates (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine ArithmeticGaloisAction_1.observable_derivation_residue (L.observable_tail_relation (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [ArithmeticGaloisAction_1.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact h_loc_24363 a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact ArithmeticGaloisAction_1.scale_le_prime_power L hF (by have := L.residue_eq_2; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.exists_residue_coordinate_approximation hk.le ((P : ℕ) ^ sc.n)
      refine ArithmeticGaloisAction_1.residual_eq_hybrid L k hk ((ArithmeticGaloisAction_1.split_residue_coordinates L k)) (L.integral_coordinate_family k) ((ArithmeticGaloisAction_1.integral_coordinate_skip_index L k hk)) _ E hE (hpr.trans ?_)
      have := ArithmeticGaloisAction_1.prime_power_scale_error_le L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine ArithmeticGaloisAction_1.prime_pow_mul_scale_le L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.one_le_b; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.level_eq
        have := L.one_le_b
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (ArithmeticGaloisAction_1.prime_power_le_exp L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.reconstruct_basis_coordinates_mod hk.le]
      exact ArithmeticGaloisAction_1.loc_adjoint_residual (L.uniform_basis_coordinates hk.le)
    · have e : exists_uniform_adjoint_residual_bound ((ArithmeticGaloisAction_1.split_residue_coordinates L k) (.inr eventually_eq_of_equal_invariants)) = L.exi_138 (k + 1) := by
        rw [ArithmeticGaloisAction_1.integral_coordinate_skip_index L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.minor_average_bound hk).trans h_lt_332
    · rw [L.split_residue_residual k hk] at hx
      exact hx
    · rw [L.split_residue_residual k hk] at hx'
      exact hx'
  · have := ArithmeticGaloisAction_1.split_index_ne_zero L k
    rw [dist_comm]
    refine H w sc g hF.log_terms_le_fractional_powers L.q₀ hF.modulus_le_two_mul_pow (Fin k) (Fin (L.n - k)) eventually_eq_of_equal_invariants hcard
      (fun α => t.trunc (L.n - L.insert_pivot_index k α)) (fun _ _ => rfl) hf l Lp hw1 exists_norm_reduction hF.weight_sequence_bounds
      (L.MonotoneOrbitBounds k) ((ArithmeticGaloisAction_1.split_index_type L k)) ((ArithmeticGaloisAction_1.split_fiber_type L k)) (L.X k) ((ArithmeticGaloisAction_1.low L k)) ((ArithmeticGaloisAction_1.high L k)) hei_109 h_loc_13721 ((ArithmeticGaloisAction_1.uniformization_extend_coordinate L k hk))
      ((ArithmeticGaloisAction_1.split_index L k)) ((ArithmeticGaloisAction_1.split_integral_residue_coordinates L c' k)) ?_ h_loc_23196 ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ hle_124 ?_ (exists_uniform_adjoint_residual_bound (L.X k))
      (L.small (L.witt_root_polynomial_bounds c') k) (ArithmeticGaloisAction_1.loc_adjoint_residual (ArithmeticGaloisAction_1.uniformization_of_lt L hk)) ?_ (h_loc_24386 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact ArithmeticGaloisAction_1.uniformization_of_lt L (by have := a.2; omega)
      · have := b.2
        show siegel_uniformization_1 (derivation_residue_set _ (L.integral_prime_coordinate c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine ArithmeticGaloisAction_1.uniform_derivation_residue_reduce (m := L.MonotoneOrbitBounds (k + 1 + b)) (by simp [ArithmeticGaloisAction_1.split_index, h]) ?_
          rw [ArithmeticGaloisAction_1.integral_prime_coordinate_small L c' (by omega) h]
          exact L.small_basis_coordinates_mod hc' h
        · refine ArithmeticGaloisAction_1.uniform_derivation_residue_reduce (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [ArithmeticGaloisAction_1.split_index, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, ArithmeticGaloisAction_1.integral_prime_coordinate_last L c' hk, ArithmeticGaloisAction_1.derivation_residue_section L]
          exact ArithmeticGaloisAction_1.remainder_uniformization L
    · intro b ω ω' e
      have := b.2
      show derivation_residue_set _ (L.integral_prime_coordinate c' k (k + 1 + b)) ω = derivation_residue_set _ (L.integral_prime_coordinate c' k (k + 1 + b)) ω'
      simp only [ArithmeticGaloisAction_1.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [ArithmeticGaloisAction_1.integral_prime_coordinate_small L c' (by omega) h]
        refine ArithmeticGaloisAction_1.observable_derivation_residue (L.small_observable_relation c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, ArithmeticGaloisAction_1.integral_prime_coordinate_last L c' hk]
        simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, e.2.2]
    · rintro (a | b)
      · exact h_loc_24363 a
      · have := b.2
        simp only [ArithmeticGaloisAction_1.split_index, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact ArithmeticGaloisAction_1.scale_le_prime_power L hF (by have := L.residue_eq_2; omega) (by omega)
        · exact ArithmeticGaloisAction_1.scale_le_prime_power L hF le_rfl (by have := L.residue_eq_2; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.exists_distinct_coordinate_mismatch hc' hk.le ((P : ℕ) ^ sc.n)
      exact ArithmeticGaloisAction_1.residual_eq_hybrid L k hk ((ArithmeticGaloisAction_1.split_integral_residue_coordinates L c' k)) (L.integral_prime_coordinate c' k) ((ArithmeticGaloisAction_1.prime_coordinate_skip_index L hc' k hk)) _ E hE
        (hpr.trans (ArithmeticGaloisAction_1.prime_power_scale_error_le L hF hP))
    · simp only [ArithmeticGaloisAction_1.split_index, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine ArithmeticGaloisAction_1.prime_pow_mul_scale_le L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine ArithmeticGaloisAction_1.prime_pow_mul_scale_le L hF ?_
        have := L.residue_eq_2
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (ArithmeticGaloisAction_1.prime_power_le_exp L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.one_le_b; omega))
    · rw [← L.small_set_preimage hc' hk]
      exact ArithmeticGaloisAction_1.loc_adjoint_residual (L.small_basis_coordinates_mod hc' hk)
    · have e : exists_uniform_adjoint_residual_bound ((ArithmeticGaloisAction_1.split_integral_residue_coordinates L c' k) (.inr eventually_eq_of_equal_invariants)) = L.integral_prime_coordinate c' k (k + 1) := by
        rw [ArithmeticGaloisAction_1.prime_coordinate_skip_index L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (ArithmeticGaloisAction_1.event_measure_mono fun ω h => ?_) ((L.adjoint_residual_sum_le_inv hc' hk).trans h_lt_332)
      split_ifs at h with h1
      · rwa [ArithmeticGaloisAction_1.integral_prime_coordinate_small L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.witt_root_polynomial_bounds c') L.n = L.witt_root_polynomial_bounds c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, ArithmeticGaloisAction_1.integral_prime_coordinate_last      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [witt_root_polynomial_bounds]
        ring
    · rw [L.shifted_split_residue_residual hc' k hk] at hx
      exact hx
    · rw [L.shifted_split_residue_residual hc' k hk] at hx'
      exact hx'

end PrimeBoundParameters
end com_125
