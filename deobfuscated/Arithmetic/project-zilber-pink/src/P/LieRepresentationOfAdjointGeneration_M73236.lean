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
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.blo_104.mono_left R.hU)).eventually_ge_atTop c
theorem eventually_scale_power_identities : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.hom_200 i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.hom_200 i ^ 2 := by
  filter_upwards [(R.blo_104.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [hom_200, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem generation_bound_le_cube : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.lie_representation_of_adjoint_generation i ∧ R.hom_200 i ^ 3 ≤ R.lie_representation_of_adjoint_generation i ∧ (R.lie_representation_of_adjoint_generation i : ℝ) ≤ 2 * R.hom_200 i ^ 3 := by
  filter_upwards [R.eventually_ge_constant 1] with i h
  have h3 : 1 ≤ R.hom_200 i ^ 3 := one_le_pow₀ h
  simp only [lie_representation_of_adjoint_generation]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.hom_200 i ^ 3)]
end UltrafilterScale

theorem mul_pow_le_pow_of_lt {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem log_bound_le_pow_2 {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_le_350 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : triple_degree_estimate d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have eta_100 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_loc_14320 : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have integral_base_of_positive_level : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left eta_100 (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold triple_degree_estimate
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
theorem log_scale_le_weight : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.hom_200 i := by
  filter_upwards [R.hU S.scale_product_le_lambda, R.hU S.bounded_basis_of_large_gap] with i h h'
  exact ⟨h, h'⟩
theorem tendsto_scale_at_top : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_at_top_1.mono_left R.hU)

def sequence_level_condition (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (k * R.lie_representation_of_adjoint_generation i) ∧ S.d.D (y i) ≤ R.hom_200 i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem sequence_level_one_of_small_range (h : S.SmallRangeSequence y) : S.sequence_level_condition 1 y := by
  obtain ⟨ρ, scaled_pair_sum, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.eventually_scale_power_identities, R.generation_bound_le_cube, S.log_scale_le_weight, R.eventually_ge_constant 1, R.eventually_ge_constant c,
    R.eventually_ge_constant c'] with i hi hi' ⟨blo_104, hJ'⟩ ⟨_, add_le_mul_add_div, _⟩ ⟨_, hl⟩ t1 scaled_matrix_product_expansion h_arg_14254
  refine ⟨h.fin i, (scaled_pair_sum i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.lie_representation_of_adjoint_generation i := hi.trans ((mul_pow_le_pow_of_lt scaled_matrix_product_expansion t1 (by norm_num : 2 < 3)).trans add_le_mul_add_div)
    have : ρ i ≤ R.lie_representation_of_adjoint_generation i := by exact_mod_cast this
    omega
  · rw [blo_104, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.hom_200 i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.hom_200 i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.hom_200 i ^ 2 * R.hom_200 i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.hom_200 i ^ 22 := by ring
      _ ≤ R.hom_200 i ^ (22 + 1) := mul_pow_le_pow_of_lt h_arg_14254 t1 (by norm_num)

theorem sequence_level_condition.box (h : S.sequence_level_condition 1 y) (h' : S.sequence_level_condition 1 z) : S.sequence_level_condition 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.generation_bound_le_cube, R.eventually_ge_constant 3, R.eventually_ge_constant (8 * S.c₀)]
    with i ⟨exists_map_of_commuting_action, ly, exists_gl_of_dyadic_inverse⟩ ⟨finite_of_separating_valuations, mem_span_bounded_kernel_vectors, derivation_eq_on_transcendence_basis⟩ ⟨r1, _, r2⟩ matrix_submodule_bound_combined scaled_matrix_product_expansion
  rw [one_mul] at ly mem_span_bounded_kernel_vectors
  have t1 : (1 : ℝ) ≤ R.hom_200 i := by linarith
  have h_loc_1158 : (1 : ℝ) ≤ R.lie_representation_of_adjoint_generation i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨exists_map_of_commuting_action.box finite_of_separating_valuations, by rw [two_mul]; exact ly.box mem_span_bounded_kernel_vectors, ?_⟩
  have main := S.d.local_divisor_weight_add_le (DenseRationalPlaceSystem.LocalDivisorSpaces.triv _) S.hA.box one_pos h_loc_1158 exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 ly)
    (scale_radius_one_iff.2 mem_span_bounded_kernel_vectors)
  simp only [SubspaceDegree.log_triv_eq_degree, div_one] at main
  have eta_100 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.lie_representation_of_adjoint_generation i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.lie_representation_of_adjoint_generation i))
  have sq : (R.lie_representation_of_adjoint_generation i : ℝ) ^ 2 ≤ 4 * R.hom_200 i ^ 6 := by nlinarith
  calc _ ≤ R.hom_200 i ^ (22 + 1) + R.hom_200 i ^ (22 + 1) + S.c₀ * R.lie_representation_of_adjoint_generation i * (2 * R.lie_representation_of_adjoint_generation i) := by linarith
    _ = 2 * R.hom_200 i ^ 23 + 2 * S.c₀ * (R.lie_representation_of_adjoint_generation i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.hom_200 i ^ 23 + 8 * S.c₀ * R.hom_200 i ^ 6 := by nlinarith
    _ ≤ 2 * R.hom_200 i ^ 23 + R.hom_200 i ^ 23 := by gcongr; exact mul_pow_le_pow_of_lt scaled_matrix_product_expansion t1 (by norm_num)
    _ ≤ R.hom_200 i * R.hom_200 i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.hom_200 i)   23]
    _ = R.hom_200 i ^ (22 + 2) := by ring

theorem lie_integral_filtration_bounds (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (3 * R.lie_representation_of_adjoint_generation i) ∧
      S.d.D (y i) ≤ R.hom_200 i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (z i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z i) (3 * R.lie_representation_of_adjoint_generation i) ∧ S.d.D (z i) ≤ R.hom_200 i ^ 60) :
    ∀ᶠ p in R.prime_scale_filter, dist (S.A.map_105 p.2 (y p.1 ⊞₂ z p.1)) (S.A.map_105 p.2 (y p.1) ⊞₂ S.A.map_105 p.2 (z p.1)) ≤ 1 := by
  refine (exists_bounded_integral_approximation (ρ := fun i => 3 * R.lie_representation_of_adjoint_generation i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.eventually_scale_power_identities, R.generation_bound_le_cube, R.eventually_ge_constant 6]
    with i ⟨exists_map_of_commuting_action, ly, exists_gl_of_dyadic_inverse⟩ ⟨finite_of_separating_valuations, mem_span_bounded_kernel_vectors, derivation_eq_on_transcendence_basis⟩ ⟨blo_104, _⟩ ⟨r1, _, r2⟩ polynomial_criterion_of_valuation_reduction
  have t1 : (1 : ℝ) ≤ R.hom_200 i := by linarith
  have continuous_derivative_bound_3 : R.J i ^ 3 = R.hom_200 i ^ 60 := by rw [blo_104, ← pow_mul]
  refine ⟨exists_map_of_commuting_action, finite_of_separating_valuations, ly, mem_span_bounded_kernel_vectors, by omega, ?_, continuous_derivative_bound_3 ▸ exists_gl_of_dyadic_inverse, continuous_derivative_bound_3 ▸ derivation_eq_on_transcendence_basis⟩
  push_cast
  calc 3 * (R.lie_representation_of_adjoint_generation i : ℝ) ≤ 6 * R.hom_200 i ^ 3 := by linarith
    _ ≤ R.hom_200 i ^ 4 := mul_pow_le_pow_of_lt polynomial_criterion_of_valuation_reduction t1 (by norm_num)
    _ ≤ R.hom_200 i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := blo_104.symm

theorem sequence_level_condition.tendsto_inner_completion_zero (h : S.sequence_level_condition 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (3 * R.lie_representation_of_adjoint_generation i) ∧
    S.d.D (y i) ≤ R.hom_200 i ^ 60 := by
  filter_upwards [h, R.eventually_ge_constant 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem auxiliary_representation_bounds {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.sequence_level_condition k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (bounded_correspondence_of_pairing S.A (y · i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (bounded_correspondence_of_pairing S.A (y · i)) (3 * (k * R.lie_representation_of_adjoint_generation i)) ∧
      S.d.D (bounded_correspondence_of_pairing S.A (y · i)) ≤ R.hom_200 i ^ 60) ∧
    ∀ᶠ p in R.prime_scale_filter, dist (S.A.map_105 p.2 (bounded_correspondence_of_pairing S.A (y · p.1))) (residue_triple_value_1 S.A p.2 fun v => S.A.map_105 p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.type_a_weight_parity_condition (y v i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y v i) (k * R.lie_representation_of_adjoint_generation i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ triple_degree_estimate S.d S.c₀ (y · i) (k * R.lie_representation_of_adjoint_generation i)) ∧
      ∀ P, dist (S.A.map_105 P (bounded_correspondence_of_pairing S.A (y · i))) (residue_triple_value_1 S.A P fun v => S.A.map_105 P (y v i)) ^ 2 ≤
        12 * ((k * R.lie_representation_of_adjoint_generation i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.type_a_weight_parity_condition (y v i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y v i) (k * R.lie_representation_of_adjoint_generation i)
    · obtain ⟨-, -, -, err, e0, eval_sum_smul_basis, exists_valuation_witnesses⟩ := pairing_correspondence_bound S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨eval_sum_smul_basis, exists_valuation_witnesses⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.type_a_weight_parity_condition (y v i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y v i) (k * R.lie_representation_of_adjoint_generation i)) ∧
      triple_degree_estimate S.d S.c₀ (y · i) (k * R.lie_representation_of_adjoint_generation i) ≤ R.hom_200 i ^ 60 ∧
      12 * ((k * R.lie_representation_of_adjoint_generation i : ℕ) : ℝ) ≤ R.hom_200 i ^ 40 ∧
      R.J i = R.hom_200 i ^ 20 ∧ 1 ≤ R.hom_200 i := by
    filter_upwards [Filter.eventually_all.2 h, R.generation_bound_le_cube, R.eventually_scale_power_identities, R.eventually_ge_constant 13,
      R.eventually_ge_constant (5 * S.c₀), R.eventually_ge_constant 48] with i wed_100 ⟨_, _, r2⟩ ⟨blo_104, _⟩ h_lt_155 scaled_matrix_product_expansion h_arg_3858
    have t1 : (1 : ℝ) ≤ R.hom_200 i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h_loc_8961 : ((k * R.lie_representation_of_adjoint_generation i : ℕ) : ℝ) ≤ 4 * R.hom_200 i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.lie_representation_of_adjoint_generation i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(wed_100 v).1, (wed_100 v).2.1⟩, log_bound_le_pow_2 S.hA.nonneg h_lt_155 scaled_matrix_product_expansion h_loc_8961 fun v =>
      (wed_100 v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, blo_104, t1⟩
    calc 12 * ((k * R.lie_representation_of_adjoint_generation i : ℕ) : ℝ) ≤ 48 * R.hom_200 i ^ 3 := by linarith
      _ ≤ R.hom_200 i ^ 4 := mul_pow_le_pow_of_lt h_arg_3858 t1 (by norm_num)
      _ ≤ R.hom_200 i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := pairing_correspondence_bound S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.eventually_le_inv_scale_sq err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, blo_104, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.hom_200 i ^ 60 := hb
      _ ≤ R.hom_200 i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [blo_104, ← pow_mul])
  filter_upwards [small, R.tendsto_fst_ultrafilter.eventually good] with p hp ⟨hg, _, h12, blo_104, t1⟩
  have product_function_ne_zero : R.hom_200 p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.lie_representation_of_adjoint_generation p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.hom_200 p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [blo_104, ← pow_mul]; field_simp

variable (S) in
theorem constant_is_little_o_prime_scale (c : ℝ) : (fun _ => c) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_scale_at_top.comp R.tendsto_fst_ultrafilter)))
theorem square_corner_bounds_of_dist_le_one {w w' : S.local_approximation_bound} (h : ∀ᶠ p in R.prime_scale_filter, dist (w p) (w' p) ≤ 1) : S.SquareCornerBounds w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (constant_is_little_o_prime_scale S 1)

theorem spanning_family_indicator_eq (y : Fin 3 → S.A.M.F) : S.exi_200 (y 0) (y 1) (y 2) = bounded_correspondence_of_pairing S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold ResidueDerivationData.exi_200
  rw [e]
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
