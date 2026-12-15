module
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.ExistsMaximalIdealOfValuation_M89781
import P.ExistsUniformWeightPowerBound_M00188
public import P.AffineRelationSystem_M06503
public import P.EventuallyDistBoundOfIntegrable_M00955
public import P.WittLevelRepresentationBound_M08541

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ}
private theorem _root_.w_arith.ResidueBasisLifts.eventually_inverse_scale_bounds (k : ℝ) (c : ℕ)
    (hT : k ≤ w_arith.ResidueBasisLifts.Ari_100.T) :
    ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, 0 < s.inu_100 (c + 1) ∧ k * s.inu_100 (c + 1) ≤ s.inu_100 c ∧ s.inu_100 c ≤ 1 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_scaled_shift_le k 0 c hT,
    w_arith.ResidueBasisLifts.eventually_pos_and_antitone] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.inu_100] using anti (Nat.zero_le c)⟩
private theorem _root_.w_arith.ResidueBasisLifts.eventually_tuple_closure_bound_1 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (h_loc_7519 : b + 2 * c + 1 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => s.lam ^ b * f p.1 ≤ s.inu_100 c ^ 2 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_ninth_pow_le_bound h₀,
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 (b + 2 * c) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s prime_measure_cutoff hc hb blo_104 hl f h0 sum
  clear h_loc_7519
  rw [one_mul] at hc hb
  have h_loc_16021 : 0 < s.J := by linarith
  have inu_100 : s.inu_100 c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (hol_101.small_exception_of_bounded_prime_sums f h0 (inv_pos.2 h_loc_16021) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.inu_100 c * s.J⁻¹ * PrimeLocalAnalysis.prime_measure_cutoff C₀ s.J := by rw [inu_100]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.inu_100 c ^ 2 := by rw [inu_100]; field
variable (hA : UniformBoxBounds d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.w_arith.ResidueBasisLifts.prime_measure_power_bound (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ x : configuration_space prime_measure_index, x.EventualResidueModel → isi_100 (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.inu_100 c := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_dist_bound_of_integrable (c + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_inverse_scale_bounds 2 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eval_threshold_atom 121 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq 1 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq (2 * C) 1 (w_arith.ResidueBasisLifts.twice_le_arithmetic_threshold C) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear h_loc_7519
  have hn : isi_100 (A.F x) ≤ s.t := (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have nonproportional_of_distinct_unit_residues : 10 * √s.t * isi_100 (A.F x) ≤ a := by
    have root : 11 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √s.t * √s.t = s.t := Real.mul_self_sqrt (by linarith)
    calc 10 * √s.t * isi_100 (A.F x) ≤ 10 * √s.t * s.t := by gcongr
      _ ≤ (s.t - 1) * s.t := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (integrable_of_eventual_residue_model hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) nonproportional_of_distinct_unit_residues
  obtain ⟨fin, height⟩ := hA.differential_height_data_of_coordinates_2 x _ 0 δ₀ a hx
  have mab_100 : dist (((A.F x).modular_transition _ 0 δ₀).prime_weight_bound_of_uniform_estimate a) (A.F x) ≤ s.inu_100 c := by
    have exists_eval_growth_lipschitz := (Mri_100.lipschitz_scaled_projection a).dist_le_mul (A.F x) ((A.F x).modular_transition _ 0 δ₀)
    have round := Mri_100.dist_discretization_le (θ := 0) δ₀ (A.F x)
    rw [paired_integrals_unit A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at exists_eval_growth_lipschitz
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).modular_transition _ 0 δ₀).prime_weight_bound_of_uniform_estimate a) (A.F x) ((A.F x).prime_weight_bound_of_uniform_estimate a)]
  obtain ⟨exists_maximal_ideal_of_valuation, mean⟩ := dist_normalize_le_of_zero (paired_integrals_unit A) (((A.F x).modular_transition _ 0 δ₀).prime_weight_bound_of_uniform_estimate a) (A.toNormalizedMeasureAction.eventual_residue_invariants hx).1
  refine ⟨_, (IsRat.exists_maximal_ideal_of_valuation hA fin (filtration_level_of_weight_bound a _)).mono (by linarith) (height.trans ?_), exists_maximal_ideal_of_valuation.trans mab_100⟩
  have := mul_le_mul_of_nonneg_left (show isi_100 (A.F x) + s.inu_100 (c + 1) ≤ 2 * s.t by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.w_arith.ResidueBasisLifts.eventually_entropy_le_of_local (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ {Γ : Type} (Z : characteristic_locus → Γ), Loc Z → H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤ s.inu_100 c) :=
  ⟨1, rfl, (w_arith.ResidueBasisLifts.prime_measure_power_bound hA c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))).mono fun _ h _ _ int_109 hH => h _ (eventual_residue_model_of_local int_109) ((local_value_sq_eq int_109).trans_le hH)⟩
theorem _root_.w_arith.ResidueBasisLifts.normalized_prime_estimate (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ I : Finset prime_measure_index, H (fin_110 I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (finite_coordinate_element A.toNormalizedMeasureAction I) ≤ s.inu_100 c) :=
  ⟨1, rfl, (w_arith.ResidueBasisLifts.prime_measure_power_bound hA c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))).mono fun _ h I hH => h _ (eventual_residue_model_top I) ((finite_coordinate_integrable_and_norm_sq I).2.trans_le hH)⟩
include h₀
private theorem _root_.w_arith.ResidueBasisLifts.exists_close_pair (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 4 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.inu_100 (c + 1) ∧ dist z' z ≤ 2 * s.inu_100 (c + 1) ∧ A.type_a_weight_parity_condition (y' ⊞₂ z') ∧
      filtration_level_condition (y' ⊞₂ z') (R + R' + 4 * s.inu_100 (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      hol_101 (s.inu_100 (c + 1)) fun p : TupleClosureAxioms C₀ s.J =>
        dist (A.map_105 p.1 (y' ⊞₂ z')) (A.map_105 p.1 y' ⊞₂ A.map_105 p.1 z') ≤ s.inu_100 (c + 1) ∧
        dist y' z' ≤ dist (A.map_105 p.1 y') (A.map_105 p.1 z') + s.inu_100 (c + 1) := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_tuple_closure_bound_1 h₀ (c + 1) (c + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_inverse_scale_bounds 2 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 16 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter (8 * C) (w_arith.ResidueBasisLifts.eight_mul_le_scale C),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 (3 * c + 2) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale 3 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s field_condition_of_adjoint_spectrum ⟨δ₀, δ₁, δ₂⟩ hl hC h_le_2706 blo_104 y z R R' B B' hy hz hR hR' hB hB'
  clear h_loc_7519
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    exists_close_prime_approximation (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have height_margin_inequality : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.inu_100 (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.inu_100, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact blo_104.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (field_condition_of_adjoint_spectrum f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.inu_100 (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.map_105 p.1 y') (y := A.map_105 p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.w_arith.ResidueBasisLifts.eventually_exists_rat_combination (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 4 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.inu_100 c ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 w) (A.map_105 p.1 y ⊞₂ A.map_105 p.1 z) ≤ s.inu_100 c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.exists_close_pair hA h₀ c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_inverse_scale_bounds 9 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear h_loc_7519
  obtain ⟨y', z', ny, nz, fin, range, height, field_condition_of_adjoint_spectrum⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have mab_100 := dist_translate_scaled_sum y' z' y z
  obtain ⟨exists_maximal_ideal_of_valuation, mean⟩ := dist_normalize_le_of_zero (paired_integrals_unit A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [Mri_100.filtration_sum_projection, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.exists_maximal_ideal_of_valuation hA fin range).mono (by linarith) height, by linarith,
    field_condition_of_adjoint_spectrum.mono (by linarith) fun p hp => ?_⟩
  have shift := dist_map_to_residue_field_le p.1 (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y' ⊞₂ z')
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.dist_scalar_action (paired_integrals_unit A), abs_neg, ← Mri_100.exists_maximal_ideal_of_valuation] at shift
  linarith [hp.1, dist_map_to_residue_field_le p.1 y' y, dist_map_to_residue_field_le p.1 z' z,
    dist_translate_scaled_sum (A.map_105 p.1 y') (A.map_105 p.1 z') (A.map_105 p.1 y) (A.map_105 p.1 z),
    dist_triangle4 (A.map_105 p.1 (y' ⊞₂ z').exists_maximal_ideal_of_valuation) (A.map_105 p.1 (y' ⊞₂ z')) (A.map_105 p.1 y' ⊞₂ A.map_105 p.1 z')
      (A.map_105 p.1 y ⊞₂ A.map_105 p.1 z)]
private theorem _root_.w_arith.ResidueBasisLifts.exists_scaled_rational_approximation_1 (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 6 * c + 7 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (large_parameter_bound_add u N) ≤ N * s.inu_100 (2 * c + 1) ∧
      hol_101 (N * s.inu_100 (2 * c + 1)) fun p : TupleClosureAxioms C₀ s.J =>
        dist (A.map_105 p.1 w) (large_parameter_bound_add (fun i => A.map_105 p.1 (u i)) N) ≤ N * s.inu_100 (2 * c + 1)) := by
  obtain ⟨C', h_arg_5657, box⟩ := w_arith.ResidueBasisLifts.eventually_exists_rat_combination hA h₀ (2 * c + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 3 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 C' (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s box hl hc hC blo_104 u N R B hu hN hR hB
  clear h_loc_7519 h_arg_5657
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.exists_bounded_local_ideal_expansion hA, by simp [large_parameter_bound_add], .pri_100 (by simp) fun p => ?_⟩
    simpa [large_parameter_bound_add] using gauge_eq_zero_iff.1 ((residue_map_preserves_invariants (A := A) p.1 0).2.trans prime_local_map_zero)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, mab_100, field_condition_of_adjoint_spectrum⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', exists_rat_of_ad_cube, valuation_aeval_lt_one_iff_specialize, h_arg_11278⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [large_parameter_bound_add, Nat.cast_succ]
    refine ⟨w', exists_rat_of_ad_cube.mono (by linarith) (by linarith), ?_, (field_condition_of_adjoint_spectrum.eve_100 h_arg_11278).mono (by linarith) fun p hp => ?_⟩
    · have := dist_translate_scaled_sum w (u N) (large_parameter_bound_add u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (large_parameter_bound_add u N ⊞₂ u N)]
    · have := dist_translate_scaled_sum (A.map_105 p.1 w) (A.map_105 p.1 (u N)) (large_parameter_bound_add (fun i => A.map_105 p.1 (u i)) N) (A.map_105 p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.map_105 p.1 w') (A.map_105 p.1 w ⊞₂ A.map_105 p.1 (u N))
        (large_parameter_bound_add (fun i => A.map_105 p.1 (u i)) N ⊞₂ A.map_105 p.1 (u N))]
theorem _root_.w_arith.ResidueBasisLifts.eventually_exists_rat_approx_of_is_rat (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 6 * c + 7 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (finite_sequence_average u N) ≤ s.inu_100 c ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist (A.map_105 p.1 w) (finite_sequence_average (fun i => A.map_105 p.1 (u i)) N) ≤ s.inu_100 c) := by
  obtain ⟨C', h_arg_5657, sums_1⟩ := w_arith.ResidueBasisLifts.exists_scaled_rational_approximation_1 hA h₀ c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sums_1,
    w_arith.ResidueBasisLifts.eventually_scaled_shift_le 1 c c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_pos_and_antitone] with s sums_1 small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear h_loc_7519 h_arg_5657
  obtain ⟨w, rat, mab_100, field_condition_of_adjoint_spectrum⟩ := sums_1 u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.inu_100 (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.inu_100 c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (MetricCone.dist_smul_smul _ _ _).trans_le (mean _ mab_100), field_condition_of_adjoint_spectrum.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    exact (MetricCone.dist_smul_smul _ _ _).trans_le (mean _ hp)
theorem _root_.w_arith.ResidueBasisLifts.residue_map_expands_distance (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 4 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => dist y z ≤ dist (A.map_105 p.1 y) (A.map_105 p.1 z) + s.inu_100 c := by
  filter_upwards [w_arith.ResidueBasisLifts.exists_close_pair hA h₀ c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_inverse_scale_bounds 9 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear h_loc_7519
  obtain ⟨y', z', ny, nz, -, -, -, field_condition_of_adjoint_spectrum⟩ := pair y z R R B B hy hz hR hR hB hB
  refine field_condition_of_adjoint_spectrum.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_map_to_residue_field_le p.1 y' y, dist_map_to_residue_field_le p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.map_105 p.1 y') (A.map_105 p.1 z') (A.map_105 p.1 y) (A.map_105 p.1 z)]
theorem _root_.w_arith.ResidueBasisLifts.eventually_tuple_exception_bound (c : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 3 * c + 2 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k), (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ E' : weighted_atlas_transform.Data_1 (A.res p.1).M k, E.IsValuationRingSpecialization p.1 E' →
      ∀ x : ℤ × ℤ, E'.uniform_polynomial_criterion (x.1, x.2) →
      dist (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin x))) (E'.exi_113 (x.1, x.2)) ≤ s.inu_100 c := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_tuple_closure_bound_1 h₀ (c + 1) c (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 4 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 4 c (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale C (3 * c) (w_arith.ResidueBasisLifts.le_family_threshold C) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_pos_and_antitone]
    with s field_condition_of_adjoint_spectrum hl hc hC blo_104 ⟨_, _, pos, _⟩ k E hR exh_100 hD
  clear h_loc_7519
  obtain ⟨eventually_common_zero_condition, h_arg_11924, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have height_margin_inequality : C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ s.J ^ 4 :=
    calc C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ blo_104 four_ne_zero)
  refine (field_condition_of_adjoint_spectrum eventually_common_zero_condition h_arg_11924 fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons))
        ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.arithmetic_compatibility_of_three_comparisons * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ blo_104 (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h_arg_11924 _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end Ari_102.PrimeLocalAnalysis
