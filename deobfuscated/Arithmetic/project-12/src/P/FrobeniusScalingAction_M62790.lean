module

public import P.RationalAdjointSpan_M30052
public import P.IterateEqOfFiltrationAgreement_M18613
public import P.FiniteFiberMapEqModification_M81457
public import P.ApplyProjectiveRepresentative_M99356
import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace matrix_polynomial_condition
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem bilinear_form_finite_modification_1 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (s : OnePoint K) : matrix_family_bilinear_form (finite_point_modification p N z s) n' = ∑ v ∈ N, matrix_family_bilinear_form (z v) n' := by
  have sum : ∑ v ∈ N, matrix_family_bilinear_form (z v) n + ∑ v ∈ N, matrix_family_bilinear_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v wed_100 => (hn.filtration_split_iff _).1 (hk v wed_100)
  linarith [sum_pairing_le_modified_pairing p N z s n, sum_pairing_le_modified_pairing p N z s n', hn.bilinear_le_adjoint_transform (finite_point_modification p N z s)]

theorem finite_point_modification_square {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    isi_100 (finite_point_modification p N z s ⊞₂ a • n') ^ 2 = isi_100 (finite_point_modification p N z s' ⊞₂ a • n') ^ 2 := by
  rw [norm_add_sq_1, norm_add_sq_1, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, bilinear_form_finite_modification_1 hn hk, bilinear_form_finite_modification_1 hn hk,
    finite_modification_basepoint_independent p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem squared_cone_radius_continuous {X : Type*} [MetricSpace X] [MetricCone X] : Continuous fun x : X => isi_100 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem continuous_relation_space (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => linear_relation_space p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (transcendental_submodule_condition p N z').dist_le_of_approx_minimizers (transcendental_submodule_condition p N z)) ?_
  simpa using lim.tendsto z

theorem continuous_fiber_evaluation (s : OnePoint K) : Continuous fun ξ : scalar_extension_condition_1 p M => ξ.exi_113 s :=
  (LipschitzWith.mk_one fun ξ η => TranscendentalParameter.controlled_differential_dist_le ξ η s).continuous

theorem continuous_matrix_action_value (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : Continuous fun ξ : scalar_extension_condition_1 p M => ξ.matrix_action_value f s c :=
  (LipschitzWith.mk_one fun ξ η => TranscendentalParameter.matrix_action_nonexpansive ξ η f s c).continuous

theorem continuous_finite_point_modification (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => finite_point_modification p N z s := by
  simp only [← finite_fiber_map_eq_modification]
  exact (continuous_fiber_evaluation s).comp (continuous_relation_space N)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuous_lift_projective_values [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => lift_projective_values p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]

def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, isi_100 (linear_relation_space p (prime_field_projective_points p K) (projective_residue_function z₀ z j)) ^ 2 + ∑ a, ∑ b, isi_100 (linear_relation_space p (prime_field_projective_points p K) (residue_point_family z a b)) ^ 2 -
    p * (isi_100 z₀ ^ 2 + ∑ j, ∑ a, isi_100 (z j a) ^ 2)

def residue_fiber_transform (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (linear_relation_space p (prime_field_projective_points p K) (projective_residue_function (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) z j)).matrix_action_value f OnePoint.infty c

def rhs (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  isi_100 (finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p (residue_fiber_transform f c z)) s ⊞₂ (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z') ^ 2

theorem projective_residue_mem_function_space (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => linear_relation_space p (prime_field_projective_points p K) (projective_residue_function z₀ z j) :=
  (continuous_relation_space _).comp (continuous_lift_projective_values fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem linear_relation_space_projective_points (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => linear_relation_space p (prime_field_projective_points p K) (residue_point_family z a b) :=
  (continuous_relation_space _).comp (continuous_lift_projective_values fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem continuous_lhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => squared_cone_radius_continuous.comp (projective_residue_mem_function_space z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      squared_cone_radius_continuous.comp (linear_relation_space_projective_points a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      squared_cone_radius_continuous.comp (continuous_apply_apply j a))))

theorem continuous_rhs (f : ℕ) (c : CoreHypotheses M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p (residue_fiber_transform f c z)) s := (continuous_finite_point_modification _ s).comp
    (continuous_lift_projective_values fun j => (continuous_matrix_action_value f _ c).comp (projective_residue_mem_function_space _ j))
  have box := continuous_pair_add.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z')))
  exact squared_cone_radius_continuous.comp box

theorem rhs_independent_of_point (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact finite_point_modification_square c.adj_100 (fun v _ => TranscendentalParameter.matrix_action_filtration_compatible _ f _ c) _ s s'

section scale_radius_condition_1
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) (e : ℕ)
include hy

theorem finite_modification_frobenius (s : OnePoint K) : finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) s =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R (coordinate_derivative_of_simple_root p e s) := by
  have hQ : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).re_quadratic_form_pos e).ne'
  have fr := rectification_map p (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, lift_projective_values, smul_inv_smul₀ ne] at fr
  rw [← modification_eq_interpolant p _ (lift_projective_values p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem relation_space_eq_scaled_orbit_parameter : linear_relation_space p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R).exi_107.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) e :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [finite_fiber_map_eq_modification, finite_modification_frobenius hy, TranscendentalParameter.polynomial_criterion_smul]; rfl

theorem lift_projective_values_at_infty : isi_100 (linear_relation_space p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t)) =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ * isi_100 (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R OnePoint.infty) := by
  rw [finite_modification_invariant p _ _ OnePoint.infty, finite_modification_frobenius hy, gauss_valuation_smul]
  rfl
end scale_radius_condition_1

omit [Algebra (ZMod p) K] in
theorem matrix_action_value_shift {Λ : ThresholdIndexedPath K} (ξ : TranscendentalParameter Λ M) (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (i : ℕ) (c' : CoreHypotheses M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.matrix_action_value (f + i) s c' = ξ.matrix_action_value f s c := by
  induction i generalizing c' with
  | zero => exact ξ.matrix_action_shift_invariant f s c c' 0 (by simpa [ThresholdIndexedPath.Q] using hz) (by simpa [ThresholdIndexedPath.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, ThresholdIndexedPath.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.matrix_action_successor_scale (f + i)]
    refine ξ.matrix_action_shift_invariant _ s _ c' 0 ?_ ?_
    · simpa [CoreHypotheses.smul, step] using hz
    · simpa [CoreHypotheses.smul, step] using hz'

section GaloisEquivariantPlaneData
variable {f i : ℕ} {c : CoreHypotheses M} {P : GaloisEquivariantPlaneData p M} (hz : P.c.z = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • c.z)
  (hz' : P.c.z' = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem frobenius_scaling_action (f i : ℕ) (x : M.F) :
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • x = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • x := by
  rw [smul_smul, show (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f * (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i by
    simp [ThresholdIndexedPath.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).re_quadratic_form_pos i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem lift_projective_values_smul (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    projective_residue_function (t • z₀) (fun j a => t • z j a) j = lift_projective_values p fun u => t • u.elim z₀ (z j) :=
  congrArg (lift_projective_values p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem residue_pair_value_smul_1 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    residue_point_family (fun j a => t • z j a) a b = lift_projective_values p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (lift_projective_values p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem projective_value_bounded_filtration (P : GaloisEquivariantPlaneData p M) (j t : OnePoint (ZMod p)) : is_bounded_integral_filtration (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem lhs_eq_scaled_sum_of_squares : lhs (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) =
    (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, isi_100 (P.projective_coordinate j) ^ 2 + ∑ a, ∑ b, isi_100 (P.residue_pair_value_1 a b) ^ 2 -
      p * (isi_100 P.c.z ^ 2 + ∑ j, ∑ a, isi_100 (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (isi_100 <| linear_relation_space p (prime_field_projective_points p K) ·) (lift_projective_values_smul _ P.c.z P.z j)).trans
    (lift_projective_values_at_infty (projective_value_bounded_filtration P j) (f + i))
  have off := fun a b => (congrArg (isi_100 <| linear_relation_space p (prime_field_projective_points p K) ·) (residue_pair_value_smul_1 _ P.z a b)).trans
    (lift_projective_values_at_infty (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [frobenius_scaling_action f i, ← hz, lhs]
  simp only [star, off, gauss_valuation_smul, mul_pow, ← Finset.mul_sum, GaloisEquivariantPlaneData.projective_coordinate, GaloisEquivariantPlaneData.residue_pair_value_1]
  simp only [projective_residue_function, residue_point_family, NNReal.coe_inv]
  ring

include hz hz' in
theorem scaled_family_eq_smul (j : OnePoint (ZMod p)) : residue_fiber_transform f c (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) j =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.H j := by
  rw [residue_fiber_transform, frobenius_scaling_action f i, ← hz, lift_projective_values_smul, relation_space_eq_scaled_orbit_parameter (projective_value_bounded_filtration P j), TranscendentalParameter.matrix_action_value_smul,
    ← matrix_action_value_shift _ f _ c i P.c hz hz', FixedPairDecomposition.projective_matrix_action_formula]
  rfl

include hz hz' in
theorem rhs_eq_scaled_weighted_square (hH : ∀ j, is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * isi_100 P.reindexed_weighted_element ^ 2 := by
  rw [rhs, funext (scaled_family_eq_smul hz hz'), finite_modification_frobenius hH, frobenius_scaling_action f i, ← hz', smul_comm, ← smul_metric_cone_box, gauss_valuation_smul, mul_pow]
  rfl
end GaloisEquivariantPlaneData

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_frobenius_scaling (f A : ℕ) (x : M.F) : Tendsto (fun i => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ •
    filtration_eq_self_of_bounded (p ^ (f + i) * (A + i)) ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.prime_weight_bound_of_uniform_estimate (A + i : ℕ))) atTop (𝓝 0) :=
    (Mri_100.tendsto_dist_approx_zero x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have relation_term_weight : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.paired_integrals_eq_diagonal) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.paired_integrals_eq_diagonal
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using relation_term_weight.add clip))
  have ne := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).re_quadratic_form_pos (f + i)).ne'
  have round := Mri_100.dist_discretization_le (θ := 0) one_pos ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) • x.prime_weight_bound_of_uniform_estimate (A + i : ℕ))
  refine (dist_triangle _ (x.prime_weight_bound_of_uniform_estimate (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [filtration_eq_self_of_bounded, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) from rfl, Mri_100.prime_weight_mul_1 ne,
    ← inv_smul_smul₀ ne (x.prime_weight_bound_of_uniform_estimate (A + i : ℕ)), MetricCone.dist_smul_smul, inv_smul_smul₀ ne, dist_comm]
  simp only [ThresholdIndexedPath.Q, ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

def approx (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : GaloisEquivariantPlaneData p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).adj_100,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := filtration_eq_self_of_bounded (p ^ (f + i) * (c.R + i)) ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) • z j a)
  int _ _ := bounded_integral_filtration_of_element _ _

theorem galois_plane_filtration_bound (count : ∀ P : GaloisEquivariantPlaneData p M, ∑ j, isi_100 (P.projective_coordinate j) ^ 2 + ∑ a, ∑ b, isi_100 (P.residue_pair_value_1 a b) ^ 2 -
      p * (isi_100 P.c.z ^ 2 + ∑ j, ∑ a, isi_100 (P.z j a) ^ 2) ≤ isi_100 P.reindexed_weighted_element ^ 2)
    (hH : ∀ (P : GaloisEquivariantPlaneData p M) j, is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have lim : Tendsto (fun i j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_frobenius_scaling f c.R (z j a)
  rw [rhs_independent_of_point f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((continuous_lhs _).tendsto z).comp lim)
    (((continuous_rhs f c _).tendsto z).comp lim) fun i => ?_
  refine ((lhs_eq_scaled_sum_of_squares (P := approx f c z i) rfl).trans_le ?_).trans_eq (rhs_eq_scaled_weighted_square rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end matrix_polynomial_condition
end Ari_102.PrimeLocalAnalysis
