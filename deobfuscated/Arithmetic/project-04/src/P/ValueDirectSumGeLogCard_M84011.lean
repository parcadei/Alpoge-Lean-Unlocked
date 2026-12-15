import P.ExistsUniformLocalOscillationBound_M88464

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateFieldSpan_1.C
open IntermediateField Set Module Submodule Filter UniformBounds_1
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem automorphism_pow_properties (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (U : Submodule k K) (i : ℕ) : span F (U : Set K) ^ i = span F ((U ^ i :) : Set K) := by
  rw [span_pow, pow_eq_span_pow_set U, span_span_of_tower]
theorem value_direct_sum_ge_log_card [CharZero k] (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) {n : ℕ} {U : Submodule k K} {τ : ℕ → ℝ} {c : ℝ} (c0 : 0 ≤ c) (t0 : ∀ d, 0 < τ d) (ana_103 : Antitone τ)
    (h : ∀ (F : IntermediateField k K) (d j N : ℕ), GeometricReductionHypotheses F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j)
    (uniform_arithmetic_bounds : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K], ∀ d ≤ n, GeometricReductionHypotheses F K → Algebra.trdeg F K = (d : ℕ) → 0 < d →
      ∃ F' : IntermediateField F K, F' ≠ ⊥ ∧ GeometricReductionHypotheses F' K ∧ ∃ j > 0, ∃ r ≥ (0 : ℝ), (∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j ∣ i →
        (exi_111 F ((U ^ i :) : Set K) : ℝ) ≤ (r * i + 1) ^ q * exi_111 E ((U ^ i :) : Set K)) ∧ ∃ J > 0, ∃ N > 0, Box F F' ((span F (U : Set K) ^ J :) : Set K) N ∧ r * J ≤ c * N)
    (d : ℕ) (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (exi_145 : d ≤ n) (g : GeometricReductionHypotheses F K) (e : Algebra.trdeg F K = d) (j J N : ℕ) (ρ : ℝ) (eventually_eq_of_equal_invariants : 0 < j)
    (is_compatible_lie_extension : 0 < N) (family_projection_1 : 0 ≤ ρ) (b : Box k F ((U ^ J :) : Set K) N) (l : ρ * J ≤ (n - d) * c * N)
    (a0 : ∀ i > 0, j ∣ i → (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico d n, (n * c * i / τ x + 1)) * exi_111 F ((U ^ i :) : Set K))
    (a1 : J ≠ 0 → ∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j ∣ i →
      (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico d n, (n * c * i / τ x + 1)) * ((ρ * i + 1) ^ q * exi_111 E ((U ^ i :) : Set K))) :
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ x ∈ Finset.range n, (n * c * i / τ x + 1) := by
  have p0 : ∀ (s : Finset ℕ) (i : ℕ), 0 ≤ ∏ x ∈ s, (n * c * i / τ x + 1) := fun s i => Finset.prod_nonneg fun x _ => by have := t0 x; positivity
  induction d using Nat.strong_induction_on generalizing F j J N ρ with
  | _ d ih =>
  rcases d.eq_zero_or_pos with rfl | d0
  · have al : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    have f1 : finrank F K = 1 := bot_eq_top_iff_finrank_eq_one.1 (top_le_iff.1 fun x _ => g x (al.isAlgebraic x))
    have := Module.finite_of_finrank_eq_succ f1
    refine frequently_atTop.2 fun m => ⟨j * (m + 1), m.le_succ.trans (Nat.le_mul_of_pos_left _ eventually_eq_of_equal_invariants), (a0 _ (by positivity) (dvd_mul_right _ _)).trans ?_⟩
    rw [Finset.range_eq_Ico]
    exact mul_le_of_le_one_right (p0 _ _) (Nat.cast_le_one.2 ((finrank_le _).trans f1.le))
  obtain ⟨F', ne, g', j', derivation_coordinate_eq_sum, r, tendsto_inv_pow_at_top_zero, cn, J', complex_sequence_estimate, N', exists_symplectic_action_with_shift, b', l'⟩ := uniform_arithmetic_bounds F d exi_145 g e d0
  obtain ⟨d', lt, e'⟩ := DifferentialFieldExtensions.drop g F' ne e
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  have f670928 : Algebra.trdeg F F' = p := by
    have a := trdeg_add_eq F F' (A := K)
    rw [e, e', Nat.cast_add] at a
    exact (Cardinal.add_nat_inj d').1 a
  have h_loc_14549 : ((p + d' : ℕ) : ℝ) ≤ n := Nat.cast_le.2 exi_145
  obtain ⟨s, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ s ≥ (0 : ℝ), s ≤ r ∧ s * J ≤ (n - (p + d' : ℕ)) * c * N ∧ ∀ (E : IntermediateField F K) (q : ℕ), Algebra.trdeg F E = q → ∀ i > 0, j * j' ∣ i →
      (finrank k (U ^ i :) : ℝ) ≤ (∏ x ∈ Finset.Ico (p + d') n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ q * exi_111 E ((U ^ i :) : Set K)) := by
    by_cases z : r * J ≤ ρ * J
    · exact ⟨r, tendsto_inv_pow_at_top_zero, le_rfl, z.trans l, fun E q t i i0 v => (a0 i i0 (dvd_of_mul_right_dvd v)).trans (mul_le_mul_of_nonneg_left (cn E q t i i0 (dvd_of_mul_left_dvd v)) (p0 _ _))⟩
    · exact ⟨ρ, family_projection_1, (lt_of_mul_lt_mul_right (not_le.1 z) J.cast_nonneg).le, l, fun E q t i i0 v => a1 (fun y => z (by simp [y])) E q t i i0 (dvd_of_mul_right_dvd v)⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have evr_100 := ((scaled_ratio_mem_valuation_subring F F' K _ _).2 b').1 N (N' * N) (mul_comm _ _).le
  rw [← pow_mul, automorphism_pow_properties] at evr_100
  have blm_100 := ((scaled_ratio_mem_valuation_subring k F K _ _).2 (((scaled_ratio_mem_valuation_subring k F K _ _).2 b).1 N' _ le_rfl)).2.2 F' _ evr_100
  rw [← pow_mul, ← pow_add] at blm_100
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have n0 : (0 : ℝ) < (N' * N : ℕ) := by positivity
  have exists_square_decomposition_of_quartic : s * (J * N' + J' * N : ℕ) ≤ (n - d') * c * (N' * N : ℕ) := by
    have u1 := mul_le_mul_of_nonneg_right s2 N'.cast_nonneg
    have mem_subfield_of_algebraic_sequence := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s1 J'.cast_nonneg).trans l') N.cast_nonneg
    have triple_sub_one_mul_eq_zero := mul_le_mul_of_nonneg_right p1 (mul_nonneg c0 n0.le)
    push_cast at u1 triple_sub_one_mul_eq_zero ⊢
    linarith
  have exi_119 : s * τ d' ≤ n * c := by
    have u1 := mul_le_mul_of_nonneg_left (h (F'.restrictScalars k) d' _ _ g' e' (by omega) (by positivity) blm_100) s0
    have mem_subfield_of_algebraic_sequence : 0 ≤ d' * c * (N' * N : ℕ) := by positivity
    exact le_of_mul_le_mul_right (by linarith) n0
  have key : ∀ (i q : ℕ) (x : ℝ), 0 ≤ x → (∏ x ∈ Finset.Ico (p + d') n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ (p + q) * x) ≤
      (∏ x ∈ Finset.Ico d' n, (n * c * i / τ x + 1)) * ((s * i + 1) ^ q * x) := fun i q x x0 => by
    rw [← Finset.prod_Ico_consecutive _ lt.le exi_145, pow_add, mul_assoc _ _ x, mul_left_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => s * i + 1) (fun _ _ => by positivity) fun y m => ?_))
      (p0 _ _)) (by positivity)
    rw [add_le_add_iff_right, le_div_iff₀ (t0 y), mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (ana_103 (Finset.mem_Ico.1 m).1) s0).trans exi_119) i.cast_nonneg
  have : IsScalarTower k F' K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' K, ← IsScalarTower.algebraMap_apply]
  refine ih d' lt F' (by omega) g' e' (j * j') _ _ s (by positivity) (by positivity) s0 blm_100 exists_square_decomposition_of_quartic
    (fun i i0 v => ((mul_vec_eq_zero_of_det_ne_zero F' p f670928 i i0 v).trans (key i 0 _ (Nat.cast_nonneg _))).trans_eq (by rw [pow_zero, one_mul])) fun _ E q t i i0 v =>
      (mul_vec_eq_zero_of_det_ne_zero (E.restrictScalars F) (p + q) ?_ i i0 v).trans (key i q _ (Nat.cast_nonneg _))
  have := (faithfulSMul_iff_algebraMap_injective F' E).2 (algebraMap F' E).injective
  rw [Nat.cast_add, ← f670928, ← t]
  exact (trdeg_add_eq F F' (A := E)).symm
end UniformPoints_1.IntermediateFieldSpan_1.C
