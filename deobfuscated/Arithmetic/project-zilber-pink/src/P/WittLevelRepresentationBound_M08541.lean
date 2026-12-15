module

public import P.ExistsUniformAdjointResidualBound_M84161
public import P.ExistsMaximalIdealOfValuation_M89781
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ}

private theorem eventually_inverse_scale_bounds (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 < s.inu_100 (c + 1) ∧ k * s.inu_100 (c + 1) ≤ s.inu_100 c ∧ s.inu_100 c ≤ 1 := by
  filter_upwards [eventually_scaled_shift_le k 0 c, eventually_le_scale_parameter 1, eventually_pos_and_antitone] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem eventually_tuple_closure_bound_1 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => s.lam ^ b * f p.1 ≤ s.inu_100 c ^ 2 := by
  filter_upwards [eventually_ninth_pow_le_bound h₀, eventually_mul_pow_le_scale 2 (b + 3 * c), eventually_le_scale 1, eventually_le_scale_parameter 1, eventually_pos_and_antitone]
    with s hn blo_104 hJ1 level_ne_one ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.inu_100 c * s.inu_100 c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.inu_100, inv_pow]; field_simp; ring
  refine hol_101.small_exception_of_bounded_prime_sums (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (blo_104.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.inu_100 c * s.inu_100 c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.inu_100 c * s.inu_100 c ^ 2)
  rw [← hx]
  linarith
private theorem witt_level_representation_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), dist_translate_scaled_sum b x c x, dist_self x]
variable (hA : UniformBoxBounds d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem prime_measure_power_bound (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ x : configuration_space prime_measure_index, x.EventualResidueModel →
    isi_100 (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.inu_100 c := by
  filter_upwards [eventually_dist_bound_of_integrable (c + 1), eval_threshold_atom 400, aeval_bind_of_aeval_eq 1 2, aeval_bind_of_aeval_eq (2 * C) 1, eventually_inverse_scale_bounds 2 c,
    eventually_le_scale_parameter 1] with s h_le_3629 ht exc_100 h_loc_11375 ⟨hδ, h2, h1⟩ level_ne_one x hx hn
  have hC := hA.nonneg
  have form_nonneg_of_mem := matrix_norm_nonneg (A.F x)
  have hn' : isi_100 (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := h_le_3629 (A.F x) a (integrable_of_eventual_residue_model hx)
    (by linarith [le_self_pow₀ (n := c + 1) level_ne_one (by omega)])
    (calc 10 * √s.t * isi_100 (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.differential_height_data_of_coordinates_2 x _ 0 hδ a hx
  have hr := Mri_100.dist_discretization_le (θ := 0) hδ (A.F x)
  rw [paired_integrals_unit A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).modular_transition _ 0 hδ
  have l := (Mri_100.lipschitz_scaled_projection a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := dist_normalize_le_of_zero (paired_integrals_unit A) (y.prime_weight_bound_of_uniform_estimate a) (A.toNormalizedMeasureAction.eventual_residue_invariants hx).1
  have hy : dist (y.prime_weight_bound_of_uniform_estimate a) (A.F x) ≤ 2 * s.inu_100 (c + 1) := by
    linarith [dist_triangle (y.prime_weight_bound_of_uniform_estimate a) ((A.F x).prime_weight_bound_of_uniform_estimate a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).prime_weight_bound_of_uniform_estimate a)]
  refine ⟨_, (IsRat.exists_maximal_ideal_of_valuation hA fin (filtration_level_of_weight_bound a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem eventually_entropy_le_of_local (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {Γ : Type} (Z : characteristic_locus → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤ s.inu_100 c := by
  exact ⟨1, (prime_measure_power_bound hA c).mono fun s hs _ Z int_109 hH =>
    hs _ (eventual_residue_model_of_local int_109) ((local_value_sq_eq (W := A.toNormalizedMeasureAction) int_109).trans_le hH)⟩
theorem normalized_prime_estimate (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ I : Finset prime_measure_index, H (fin_110 I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (finite_coordinate_element A.toNormalizedMeasureAction I) ≤ s.inu_100 c := by
  exact ⟨1, (prime_measure_power_bound hA c).mono fun s hs I hI =>
    hs _ (eventual_residue_model_top I) ((finite_coordinate_integrable_and_norm_sq (W := A.toNormalizedMeasureAction) I).2.trans_le hI)⟩
include h₀
private theorem exists_close_pair (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.inu_100 (c + 1) ∧ dist z' z ≤ 2 * s.inu_100 (c + 1) ∧ A.type_a_weight_parity_condition (y' ⊞₂ z') ∧
      filtration_level_condition (y' ⊞₂ z') (R + R' + 4 * s.inu_100 (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      hol_101 (s.inu_100 (c + 1)) fun p : TupleClosureAxioms C₀ s.J =>
        dist (A.map_105 p.1 (y' ⊞₂ z')) (A.map_105 p.1 y' ⊞₂ A.map_105 p.1 z') ≤ s.inu_100 (c + 1) ∧
        dist y' z' ≤ dist (A.map_105 p.1 y') (A.map_105 p.1 z') + s.inu_100 (c + 1) := by
  filter_upwards [eventually_tuple_closure_bound_1 h₀ (c + 1) (c + 1), eventually_le_scale_parameter (18 * C + 24), eventually_mul_pow_le_scale 1 (3 * c + 2),
    eventually_le_scale 2, eventually_inverse_scale_bounds 1 c] with s hM hl blo_104 hJ2 ⟨hδ, h1, h_loc_21736⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have level_ne_one : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ level_ne_one
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, exists_gl_of_dyadic_inverse, derivation_eq_on_transcendence_basis, fin, mem_adjoin_iff_exists_preimage, hD, pair_eq_code_of_equality, fs, hf⟩ :=
    exists_close_prime_approximation hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.inu_100 (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.inu_100, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have complex_real_data : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', exists_gl_of_dyadic_inverse, derivation_eq_on_transcendence_basis, fin, mem_adjoin_iff_exists_preimage, hD.trans (by linarith), (hM f pair_eq_code_of_equality fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have h_loc_102 := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (pair_eq_code_of_equality p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans h_loc_102),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.map_105 p.1 y') (y := A.map_105
      p.1 z')]⟩
theorem eventually_exists_rat_combination (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.inu_100 c ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 w) (A.map_105 p.1 y ⊞₂ A.map_105 p.1 z)
        ≤ s.inu_100 c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [exists_close_pair hA h₀ c, eventually_inverse_scale_bounds 9 c] with s hs ⟨hδ, h_loc_102, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', exists_gl_of_dyadic_inverse, derivation_eq_on_transcendence_basis, fin, mem_adjoin_iff_exists_preimage, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * s.inu_100 (c + 1) := by
    rw [Mri_100.filtration_sum_projection]
    linarith [abs_add_le y'.mul_volume_ball_le_lintegral_of_circle_average z'.mul_volume_ball_le_lintegral_of_circle_average, (dist_normalize_le_of_zero (paired_integrals_unit A) y' hy.mean).2,
      (dist_normalize_le_of_zero (paired_integrals_unit A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y' ⊞₂ z') ≤ 4 * s.inu_100 (c + 1) :=
    ((Mri_100.dist_scalar_action (paired_integrals_unit A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.exists_maximal_ideal_of_valuation hA fin mem_adjoin_iff_exists_preimage).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y' ⊞₂ z') (y ⊞₂ z), dist_translate_scaled_sum y' z' y z]
  · refine (dist_triangle4 _ (A.map_105 p.1 (y' ⊞₂ z')) (A.map_105 p.1 y' ⊞₂ A.map_105 p.1 z') _).trans ?_
    linarith [hp.1, (dist_map_to_residue_field_le p.1 _ _).trans sh, (dist_translate_scaled_sum _ _ _ _).trans
      (add_le_add ((dist_map_to_residue_field_le p.1 _ _).trans exists_gl_of_dyadic_inverse) ((dist_map_to_residue_field_le p.1 _ _).trans derivation_eq_on_transcendence_basis))]
private theorem exists_scaled_rational_approximation_1 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (large_parameter_bound_add u N) ≤ N * s.inu_100 (2 * c + 1) ∧
      hol_101 (N * s.inu_100 (2 * c + 1)) fun p : TupleClosureAxioms C₀ s.J =>
        dist (A.map_105 p.1 w) (large_parameter_bound_add (fun i => A.map_105 p.1 (u i)) N) ≤ N * s.inu_100 (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := eventually_exists_rat_combination hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_scale_parameter 2, eventually_mul_pow_le_scale 4 c, eventually_mul_pow_le_scale 2 (c + C'), eventually_le_scale 1] with s hs hl differential_compatibility_5 hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have complex_real_data : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.exists_bounded_local_ideal_expansion hA), (by simp [large_parameter_bound_add]),
      hol_101.pri_100 (by simp) fun p => ?_⟩
    simp only [large_parameter_bound_add, Nat.cast_zero, zero_mul]
    exact ((residue_map_preserves_invariants p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, iterated_directional_deriv, monodromy_sup⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have hlo_118 : 0 ≤ R := hu'.range.nonneg_of_filtration_level (paired_integrals_unit A)
    have hB0 : 0 ≤ B := (d.degree_nonneg_of_rank_zero hu'.fin).trans hu'.ht
    obtain ⟨w', hw', h_arg_8187, h_arg_6387⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right differential_compatibility_5 (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (h_arg_6387.eve_100 monodromy_sup).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [large_parameter_bound_add] <;> push_cast
    · linarith [witt_level_representation_bound h_arg_8187 iterated_directional_deriv]
    · linarith [witt_level_representation_bound hp.1 hp.2]
theorem eventually_exists_rat_approx_of_is_rat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (finite_sequence_average u N) ≤ s.inu_100 c ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 w) (finite_sequence_average (fun i => A.map_105 p.1 (u i)) N) ≤
        s.inu_100 c := by
  obtain ⟨C', hC'⟩ := exists_scaled_rational_approximation_1 hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_scaled_shift_le 1 c c, eventually_pos_and_antitone] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu h_loc_6076
    hR hB
  obtain ⟨w, hw, iterated_directional_deriv, monodromy_sup⟩ := hs u N R B hu h_loc_6076 hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.inu_100 (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.inu_100 c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (MetricCone.dist_smul_smul _ _ _).trans_le (sc _ iterated_directional_deriv),
    monodromy_sup.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
  exact (MetricCone.dist_smul_smul _ _ _).trans_le (sc _ hp)
theorem residue_map_expands_distance (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist y z ≤ dist (A.map_105 p.1 y) (A.map_105 p.1 z) + s.inu_100 c := by
  filter_upwards [exists_close_pair hA h₀ c, eventually_inverse_scale_bounds 9 c] with s hs ⟨hδ, h_loc_102, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', exists_gl_of_dyadic_inverse, derivation_eq_on_transcendence_basis, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', dist_map_to_residue_field_le p.1 y' y,
    dist_map_to_residue_field_le p.1 z z', dist_triangle4 (A.map_105 p.1 y') (A.map_105 p.1 y) (A.map_105 p.1 z) (A.map_105 p.1 z')]
theorem eventually_tuple_exception_bound (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k), (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ E' : weighted_atlas_transform.Data_1 (A.res p.1).M k, E.IsValuationRingSpecialization p.1 E' →
      ∀ x : ℤ × ℤ, E'.uniform_polynomial_criterion (x.1, x.2) →
      dist (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin x))) (E'.exi_113 (x.1, x.2)) ≤ s.inu_100 c := by
  filter_upwards [eventually_tuple_closure_bound_1 h₀ (c + 1) c, eventually_le_scale_parameter 4, eventually_mul_pow_le_scale 4 c, eventually_mul_pow_le_scale (4 * C) (4 * c), eventually_le_scale 2,
    eventually_pos_and_antitone] with s hM hl blo_104 hJC hJ2 ⟨_, _, hti, _⟩ k E hR exh_100 hD
  obtain ⟨eventually_common_zero_condition, e0, eval_sum_smul_basis, eval_append_rename_right⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM eventually_common_zero_condition e0 fun T => (eval_sum_smul_basis T).trans ?_).mono le_rfl fun p hp E' hle_121 x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((eval_append_rename_right p.1 E' hle_121).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left exh_100 (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right blo_104 (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end Ari_102.PrimeLocalAnalysis
