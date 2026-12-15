module

public import P.ExistsCommonPeriodModIdeal_M27851
public import P.MatrixBoundsOfEntrywiseApprox_M56830

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

namespace UltrafilterScale
variable (R : UltrafilterScale)
def hom_200 (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def lie_representation_of_adjoint_generation (i : ℕ) : ℕ := ⌈R.hom_200 i ^ 3⌉₊
theorem eventually_ge_constant (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.hom_200 i :=
  ((tendsto_rpow_atTop (by norm_num)).comp index_tendsto_at_top).eventually_ge_atTop c
theorem eventually_scale_power_identities : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.hom_200 i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.hom_200 i ^ 2 := by
  filter_upwards [index_tendsto_at_top.eventually_ge_atTop 0] with i h
  constructor
  · rw [hom_200, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [hom_200, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem generation_bound_le_cube : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.lie_representation_of_adjoint_generation i ∧ R.hom_200 i ^ 3 ≤ R.lie_representation_of_adjoint_generation i ∧ (R.lie_representation_of_adjoint_generation i : ℝ) ≤ 2 * R.hom_200 i ^ 3 := by
  filter_upwards [R.eventually_ge_constant 1] with i h
  have h₁ : 1 ≤ R.hom_200 i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UltrafilterScale

theorem mul_pow_le_pow_of_lt {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem log_bound_le_pow_2 {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_le_350 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : triple_degree_estimate d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := mul_pow_le_pow_of_lt ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have eta_100 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have finite_dimensional_algebra_continuity : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc triple_degree_estimate d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := mul_pow_le_pow_of_lt h_le_350 t1 (by norm_num)

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
theorem log_scale_le_weight : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.hom_200 i :=
  (S.scale_product_le_lambda.and S.bounded_basis_of_large_gap).filter_mono R.hU
theorem tendsto_scale_at_top : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendsto_lambda_at_top_1).mono_left R.hU

def sequence_level_condition (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (k * R.lie_representation_of_adjoint_generation i) ∧ S.d.D (y i) ≤ R.hom_200 i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem sequence_level_one_of_small_range (h : S.SmallRangeSequence y) : S.sequence_level_condition 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.eventually_ge_constant c, R.eventually_ge_constant (max c' 0), R.eventually_ge_constant 1, R.eventually_scale_power_identities, R.generation_bound_le_cube, S.log_scale_le_weight] with
    i hc hc' scaled_matrix_product_expansion h_arg_14254 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((mul_pow_le_pow_of_lt scaled_matrix_product_expansion t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.hom_200 i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.hom_200 i ^ 2 * R.hom_200 i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.hom_200 i ^ 22 := by ring
      _ ≤ _ := mul_pow_le_pow_of_lt h_arg_14254 t1 (by norm_num)

theorem sequence_level_condition.box (h : S.sequence_level_condition 1 y) (h' : S.sequence_level_condition 1 z) : S.sequence_level_condition 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_ge_constant (2 + 8 * S.c₀), R.eventually_ge_constant 1, R.generation_bound_le_cube] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ scaled_matrix_product_expansion t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.lie_representation_of_adjoint_generation i) ▸ r.box r', ?_⟩
  have box := S.d.local_divisor_weight_add_le (DenseRationalPlaceSystem.LocalDivisorSpaces.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (scale_radius_one_iff.2 r) (scale_radius_one_iff.2 r')
  simp only [SubspaceDegree.log_triv_eq_degree, div_one] at box
  have c0 := S.hA.nonneg
  have eta_100 : Real.log (2 * R.lie_representation_of_adjoint_generation i) ≤ 4 * R.hom_200 i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.hom_200 i ^ 23 + R.hom_200 i ^ 23 + S.c₀ * (2 * R.hom_200 i ^ 3) * (4 * R.hom_200 i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left eta_100 (by positivity)).trans ?_
        gcongr
    _ = 2 * R.hom_200 i ^ 23 + 8 * S.c₀ * R.hom_200 i ^ 6 := by ring
    _ ≤ 2 * R.hom_200 i ^ 23 + 8 * S.c₀ * R.hom_200 i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.hom_200 i ^ 23 := by ring
    _ ≤ _ := mul_pow_le_pow_of_lt scaled_matrix_product_expansion t1 (by norm_num)

theorem lie_integral_filtration_bounds (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (3 * R.lie_representation_of_adjoint_generation i) ∧
      S.d.D (y i) ≤ R.hom_200 i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (z i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z i) (3 * R.lie_representation_of_adjoint_generation i) ∧ S.d.D (z i) ≤ R.hom_200 i ^ 60) :
    ∀ᶠ p in R.prime_scale_filter, dist (S.A.map_105 p.2 (y p.1 ⊞₂ z p.1)) (S.A.map_105 p.2 (y p.1) ⊞₂ S.A.map_105 p.2 (z p.1)) ≤ 1 := by
  refine (exists_bounded_integral_approximation (ρ := fun i => 3 * R.lie_representation_of_adjoint_generation i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.eventually_ge_constant 6, R.eventually_scale_power_identities, R.generation_bound_le_cube] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ polynomial_criterion_of_valuation_reduction ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.hom_200 i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := mul_pow_le_pow_of_lt polynomial_criterion_of_valuation_reduction (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem sequence_level_condition.tendsto_inner_completion_zero (h : S.sequence_level_condition 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (3 * R.lie_representation_of_adjoint_generation i) ∧
    S.d.D (y i) ≤ R.hom_200 i ^ 60 := by
  filter_upwards [h, R.eventually_ge_constant 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem auxiliary_representation_bounds {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.sequence_level_condition k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (bounded_correspondence_of_pairing S.A (y · i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (bounded_correspondence_of_pairing S.A (y · i)) (3 * (k * R.lie_representation_of_adjoint_generation i)) ∧
      S.d.D (bounded_correspondence_of_pairing S.A (y · i)) ≤ R.hom_200 i ^ 60) ∧
    ∀ᶠ p in R.prime_scale_filter, dist (S.A.map_105 p.2 (bounded_correspondence_of_pairing S.A (y · p.1))) (residue_triple_value_1 S.A p.2 fun v => S.A.map_105 p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.lie_representation_of_adjoint_generation i : ℕ) : ℝ) ≤ 4 * R.hom_200 i ^ 3 := by
    filter_upwards [R.generation_bound_le_cube] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.lie_representation_of_adjoint_generation i ≤ 2 * R.lie_representation_of_adjoint_generation i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), triple_degree_estimate S.d S.c₀ (y · i) (k * R.lie_representation_of_adjoint_generation i) ≤ R.hom_200 i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.eventually_ge_constant 13, R.eventually_ge_constant (5 * S.c₀)] with i h r t₁ t₂
    exact log_bound_le_pow_2 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => pairing_correspondence_bound S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hlo_101⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.eventually_le_inv_scale_sq err (hlo_101.mono fun i h => h.1) (by
    filter_upwards [hlo_101, β, R.eventually_ge_constant 1, R.eventually_scale_power_identities] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendsto_fst_ultrafilter.eventually (hlo_101.and (range.and ((R.eventually_ge_constant 48).and R.eventually_scale_power_identities)))] with
    p hp ⟨h, r, t, e, _⟩
  have sum_vanishes_iff_on_uniqueness_sets : 0 < R.hom_200 p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.lie_representation_of_adjoint_generation p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.hom_200 p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.hom_200 p.1 ^ 3 / R.hom_200 p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (mul_pow_le_pow_of_lt t (by linarith) (by norm_num))

variable (S) in
theorem constant_is_little_o_prime_scale (c : ℝ) : (fun _ => c) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_scale_at_top.comp R.tendsto_fst_ultrafilter)))
theorem square_corner_bounds_of_dist_le_one {w w' : S.local_approximation_bound} (h : ∀ᶠ p in R.prime_scale_filter, dist (w p) (w' p) ≤ 1) : S.SquareCornerBounds w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.constant_is_little_o_prime_scale 1)

theorem spanning_family_indicator_eq (y : Fin 3 → S.A.M.F) : S.exi_200 (y 0) (y 1) (y 2) = bounded_correspondence_of_pairing S.A y := by
  rw [exi_200]
  congr
  funext v
  fin_cases v <;> rfl
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
