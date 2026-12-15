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
omit [Infinite K] in
private theorem frobenius_scale_eq_prime_pow (f : ℕ) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem bilinear_form_finite_modification_1 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (s : OnePoint K) : matrix_family_bilinear_form (finite_point_modification p N z s) n' = ∑ v ∈ N, matrix_family_bilinear_form (z v) n' := by
  have hh := (hn.filtration_split_iff _).1 (weighted_condition_finite_modification p N z s hn hk)
  have hsum : ∑ v ∈ N, matrix_family_bilinear_form (z v) n' = -∑ v ∈ N, matrix_family_bilinear_form (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v wed_100 => by linarith [(hn.filtration_split_iff _).1 (hk v wed_100)]
  linarith [sum_pairing_le_modified_pairing p N z s n, sum_pairing_le_modified_pairing p N z s n']
theorem finite_point_modification_square {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    isi_100 (finite_point_modification p N z s ⊞₂ a • n') ^ 2 = isi_100 (finite_point_modification p N z s' ⊞₂ a • n') ^ 2 := by
  rw [norm_add_sq_1, norm_add_sq_1, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, bilinear_form_finite_modification_1 hn hk,
    bilinear_form_finite_modification_1 hn hk, finite_modification_basepoint_independent p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem continuous_of_finite_coordinate_bound {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem squared_cone_radius_continuous {X : Type*} [MetricSpace X] [MetricCone X] : Continuous fun x : X => isi_100 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem continuous_relation_space (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => linear_relation_space p N z :=
  continuous_of_finite_coordinate_bound N fun z z' => (transcendental_submodule_condition p N z).dist_le_of_approx_minimizers (transcendental_submodule_condition p N z')
theorem continuous_fiber_evaluation (s : OnePoint K) : Continuous fun ξ : scalar_extension_condition_1 p M => ξ.exi_113 s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using TranscendentalParameter.controlled_differential_dist_le ξ η s : LipschitzWith 1 fun ξ : scalar_extension_condition_1 p M => ξ.exi_113 s).continuous
theorem continuous_matrix_action_value (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : Continuous fun ξ : scalar_extension_condition_1 p M => ξ.matrix_action_value f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using TranscendentalParameter.matrix_action_nonexpansive ξ η f s c : LipschitzWith 1 fun ξ : scalar_extension_condition_1 p M => ξ.matrix_action_value f s c).continuous
theorem continuous_finite_point_modification (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => finite_point_modification p N z s :=
  continuous_of_finite_coordinate_bound N fun z z' => dist_finite_modification_le p N z z' s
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
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => linear_relation_space p (prime_field_projective_points p K) (projective_residue_function z₀ z j) := by
  refine (continuous_relation_space (p := p) _).comp (continuous_lift_projective_values
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem linear_relation_space_projective_points (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => linear_relation_space p (prime_field_projective_points p K) (residue_point_family z a b) := by
  refine (continuous_relation_space (p := p) _).comp (continuous_lift_projective_values
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem continuous_lhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => squared_cone_radius_continuous.comp (projective_residue_mem_function_space z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      squared_cone_radius_continuous.comp (linear_relation_space_projective_points a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => squared_cone_radius_continuous.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem continuous_rhs (f : ℕ) (c : CoreHypotheses M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => residue_fiber_transform (K := K) f c z j :=
    (continuous_matrix_action_value f OnePoint.infty c).comp (projective_residue_mem_function_space _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p (residue_fiber_transform f c z)) s :=
    (continuous_finite_point_modification _ s).comp (continuous_lift_projective_values (y := residue_fiber_transform f c) hj)
  have := (squared_cone_radius_continuous (X := BoundedLieFiltration M)).comp ((continuous_pair_add (X := BoundedLieFiltration M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z'))))
  exact this
theorem rhs_independent_of_point (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := finite_point_modification_square (c.adj_100.smul _) (fun _ _ => c.adj_100.weighted_matrix_condition_smul_1 (TranscendentalParameter.matrix_action_filtration_compatible _ _ _ _) _) _ s s'

section scale_radius_condition_1
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) (e : ℕ)
include hy
theorem finite_modification_frobenius (s : OnePoint K) : finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) s =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R (coordinate_derivative_of_simple_root p e s) := by
  have hQ : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e ≠ 0 := (ThresholdIndexedPath.re_quadratic_form_pos _ e).ne'
  have h1 : finite_point_modification p (prime_field_projective_points p K) (fun v => (p : ℝ≥0) ^ e • lift_projective_values p (fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) v)
      (coordinate_derivative_of_simple_root p e s) = (p : ℝ≥0) ^ e • finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) s :=
    rectification_map p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • lift_projective_values p (fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) v) = lift_projective_values p y := by
    funext v; simp only [lift_projective_values, smul_smul, ← frobenius_scale_eq_prime_pow (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, modification_eq_interpolant p (prime_field_projective_points p K) (lift_projective_values p y) _ fun v _ => hy _] at h1
  rw [h1, ← frobenius_scale_eq_prime_pow (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem relation_space_eq_scaled_orbit_parameter : linear_relation_space p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t) =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • (projective_filtration_data (prime_field_projective_points p K) (lift_projective_values p y) R).exi_107.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) e := by
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
  rw [finite_fiber_map_eq_modification, TranscendentalParameter.polynomial_criterion_smul, FixedPairDecomposition.specialization_field_range, finite_modification_frobenius hy e s]
  rfl
theorem lift_projective_values_at_infty : isi_100 (linear_relation_space p (prime_field_projective_points p K) (lift_projective_values p fun t => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ • y t)) =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q e)⁻¹ * isi_100 (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R OnePoint.infty) := by
  rw [finite_modification_invariant p _ _ OnePoint.infty, finite_modification_frobenius hy e, gauss_valuation_smul]
  rfl
end scale_radius_condition_1
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem orbit_scale_succ_smul (Λ : ThresholdIndexedPath K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [ThresholdIndexedPath.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem matrix_action_value_shift {Λ : ThresholdIndexedPath K} (ξ : TranscendentalParameter Λ M) (f : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (i : ℕ) (c' : CoreHypotheses M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.matrix_action_value (f + i) s c' = ξ.matrix_action_value f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.matrix_action_shift_invariant f s c c' 0 (by simp [hz, ThresholdIndexedPath.Q, Mri_100.scalar_action_zero]) (by simp [hz', ThresholdIndexedPath.Q, Mri_100.scalar_action_zero])
  | succ i ih =>
    rw [← add_assoc, ξ.matrix_action_shift_invariant (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, orbit_scale_succ_smul, Int.cast_zero, Mri_100.scalar_action_zero]; rfl)
      (by rw [hz', orbit_scale_succ_smul, Int.cast_zero, neg_zero, Mri_100.scalar_action_zero]; rfl),
      ξ.matrix_action_successor_scale, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem frobenius_scaling_action (f i : ℕ) (x : M.F) :
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • x = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, frobenius_scale_eq_prime_pow, frobenius_scale_eq_prime_pow, frobenius_scale_eq_prime_pow, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem lift_projective_values_smul (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    projective_residue_function (t • z₀) (fun j a => t • z j a) j = lift_projective_values p fun u => t • u.elim z₀ (z j) := by
  unfold projective_residue_function; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem residue_pair_value_smul_1 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    residue_point_family (fun j a => t • z j a) a b = lift_projective_values p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold residue_point_family; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem projective_value_bounded_filtration (P : GaloisEquivariantPlaneData p M) (j t : OnePoint (ZMod p)) : is_bounded_integral_filtration (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem projective_evaluation_bounded (P : GaloisEquivariantPlaneData p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    is_bounded_integral_filtration (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem frobenius_scaled_projective_lift {f i : ℕ} {c : CoreHypotheses M} {P : GaloisEquivariantPlaneData p M} (hz : P.c.z = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • c.z) (j) :
    projective_residue_function (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) j =
      lift_projective_values p fun u => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [frobenius_scaling_action f i c.z, ← hz, lift_projective_values_smul]
section GaloisEquivariantPlaneData
variable {f i : ℕ} {c : CoreHypotheses M} {P : GaloisEquivariantPlaneData p M} (hz : P.c.z = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • c.z)
  (hz' : P.c.z' = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q i • c.z')
include hz in
theorem lhs_eq_scaled_sum_of_squares : lhs (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) =
    (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, isi_100 (P.projective_coordinate j) ^ 2 + ∑ a, ∑ b, isi_100 (P.residue_pair_value_1 a b) ^ 2 -
      p * (isi_100 P.c.z ^ 2 + ∑ j, ∑ a, isi_100 (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : isi_100 (linear_relation_space p (prime_field_projective_points p K) (projective_residue_function (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z)
      (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) j)) = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ * isi_100 (P.projective_coordinate j) := by
    rw [frobenius_scaled_projective_lift hz j]; exact lift_projective_values_at_infty (projective_value_bounded_filtration P j) (f + i)
  have ho (a b : ZMod p) : isi_100 (linear_relation_space p (prime_field_projective_points p K) (residue_point_family (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ * isi_100 (P.residue_pair_value_1 a b) := by
    rw [residue_pair_value_smul_1]; exact lift_projective_values_at_infty (projective_evaluation_bounded P a b) (f + i)
  have h0 : isi_100 (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ * isi_100 P.c.z := by
    rw [frobenius_scaling_action f i c.z, ← hz, gauss_valuation_smul]
  unfold lhs
  simp only [hs, ho, h0, gauss_valuation_smul, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem scaled_family_eq_smul (j : OnePoint (ZMod p)) : residue_fiber_transform f c (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) j =
    ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.H j := by
  unfold residue_fiber_transform; rw [frobenius_scaled_projective_lift hz j, relation_space_eq_scaled_orbit_parameter (projective_value_bounded_filtration P j) (f + i),
    ← matrix_action_value_shift _ f OnePoint.infty c i P.c hz hz', TranscendentalParameter.matrix_action_value_smul, FixedPairDecomposition.projective_matrix_action_formula]; rfl
include hz hz' in
theorem rhs_eq_scaled_weighted_square (hH : ∀ j, is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * isi_100 P.reindexed_weighted_element ^ 2 := by
  have hc : (p : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z' = ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [frobenius_scaling_action f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (scaled_family_eq_smul (f := f) hz hz'), finite_modification_frobenius hH (f + i), hc, ← smul_metric_cone_box, gauss_valuation_smul, mul_pow]; rfl
end GaloisEquivariantPlaneData

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_frobenius_scaling (f A : ℕ) (x : M.F) : Tendsto (fun i => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ •
    filtration_eq_self_of_bounded (p ^ (f + i) * (A + i)) ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • filtration_eq_self_of_bounded (p ^ (f + i) * (A + i)) ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) • x)) x
      ≤ ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ * √(paired_integrals_eq_diagonal (PeriodPairCorrespondence M)) + dist (x.prime_weight_bound_of_uniform_estimate ((A : ℝ≥0) + i)) x := by
    have hQ : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) ≠ 0 := (ThresholdIndexedPath.re_quadratic_form_pos _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [frobenius_scale_eq_prime_pow]
      push_cast
      ring
    rw [filtration_eq_self_of_bounded, hR, Mri_100.prime_weight_mul_1 hQ]
    set q := (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i)
    set w := x.prime_weight_bound_of_uniform_estimate ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).modular_transition 1 0 one_pos) w ≤ q⁻¹ * √(paired_integrals_eq_diagonal (PeriodPairCorrespondence M)) := calc
      _ = dist (q⁻¹ • (q • w).modular_transition 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [MetricCone.dist_smul_smul, dist_comm]
        gcongr
        exact (Mri_100.dist_discretization_le one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_loc_18107 : Tendsto (fun i : ℕ => ((((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [frobenius_scale_eq_prime_pow, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.prime_weight_bound_of_uniform_estimate ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((Mri_100.tendsto_filtration_approx x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (h_loc_18107.mul_const √(paired_integrals_eq_diagonal (PeriodPairCorrespondence M))).add hc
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
  have hle (i : ℕ) : lhs (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z) (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [lhs_eq_scaled_sum_of_squares (P := approx f c z i) rfl, rhs_eq_scaled_weighted_square rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_frobenius_scaling f c.R (z j a)
  rw [rhs_independent_of_point f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((continuous_lhs _).tendsto z).comp hw)
    (((continuous_rhs f c OnePoint.infty).tendsto z).comp hw) hle
end matrix_polynomial_condition
end Ari_102.PrimeLocalAnalysis
