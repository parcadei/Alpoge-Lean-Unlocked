module

public import P.AevalPreservesCongruence_M20071
import P.NormKroneckerEqMul_M07387

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeMetricCones
open ResidueDerivationData (ultrametric_theta_torsion_criterion)

def exists_integral_eigenvalue_bound (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem integral_eigenvalue_bound_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ exists_integral_eigenvalue_bound m ℓ := by
  unfold exists_integral_eigenvalue_bound; positivity
theorem valuation_coe_pos_of_ne_zero {m : ℕ} (ℓ : ultrametric_theta_torsion_criterion m) : (0 : ℝ) < m.factorization ℓ.1 := 
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem eigenvalue_bound_pos {m : ℕ} (ℓ : ultrametric_theta_torsion_criterion m) : 0 < exists_integral_eigenvalue_bound m ℓ.1 := 
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem sum_prime_weights_mul_multiplicity {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [exists_integral_eigenvalue_bound, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (ultrametric_theta_torsion_criterion m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    ResidueDerivationData.ultrametric_theta_torsion_criterion]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def eval_weighted_homogeneous_scale {m : ℕ} (ℓ : ultrametric_theta_torsion_criterion m) : {c : ℝ // 0 < c} :=
  ⟨√(exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ))⟩

variable (A : DenseRationalPlaceSystem)
abbrev prime_support_type (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).compact_chart_density_gluing n = 0}
instance (ℓ : Nat.Primes) : Had_100 (prime_support_type A ℓ) := (A.pl ℓ).density_fiber_closed_convex.hadamard_space_projective_chain
def prime_index_space (m : ℕ) : Type := PiLp 2 fun ℓ : ultrametric_theta_torsion_criterion m => scaled_space (eval_weighted_homogeneous_scale ℓ) (prime_support_type A ℓ.1)
instance (m : ℕ) : MetricSpace (prime_index_space A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : ultrametric_theta_torsion_criterion m => scaled_space (eval_weighted_homogeneous_scale ℓ) (prime_support_type A ℓ.1)))
instance (m : ℕ) : Had_100 (prime_index_space A m) :=
  inferInstanceAs (Had_100 (PiLp 2 fun ℓ : ultrametric_theta_torsion_criterion m => scaled_space (eval_weighted_homogeneous_scale ℓ) (prime_support_type A ℓ.1)))

namespace prime_index_space
variable {A} {m : ℕ}
def exists_geometric_bound_of_generators (p : prime_index_space A m) (ℓ : ultrametric_theta_torsion_criterion m) : A.X ℓ.1 := (show prime_support_type A ℓ.1 from WithLp.ofLp p ℓ).1
theorem chart_gluing_eq_zero (p : prime_index_space A m) (ℓ : ultrametric_theta_torsion_criterion m) : (A.pl ℓ.1).compact_chart_density_gluing (p.exists_geometric_bound_of_generators ℓ) = 0 := 
  (show prime_support_type A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_zero_fiber {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).compact_chart_density_gluing n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).compact_chart_density_gluing n = 0} := 
  ⟨A.pointwise_refl ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : ultrametric_theta_torsion_criterion m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).compact_chart_density_gluing (n ℓ) = 0) : prime_index_space A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_zero_fiber (h ℓ)⟩ : prime_support_type A ℓ.1)
@[simp] theorem coordinate_mk (n : ∀ ℓ : ultrametric_theta_torsion_criterion m, A.X ℓ.1) (h) (ℓ : ultrametric_theta_torsion_criterion m) :
    (mk n h).exists_geometric_bound_of_generators ℓ = n ℓ := rfl
theorem ext {p q : prime_index_space A m} (h : ∀ ℓ, p.exists_geometric_bound_of_generators ℓ = q.exists_geometric_bound_of_generators ℓ) : p = q := 
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem frame_dist_sq_eq_integral (p q : prime_index_space A m) :
    dist p q ^ 2 =
      ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1 * dist (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1) * dist (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (integral_eigenvalue_bound_nonneg _ _) (valuation_coe_pos_of_ne_zero ℓ).le)]
theorem geodesic_coordinate_eq (p q : prime_index_space A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : ultrametric_theta_torsion_criterion m) :
    (Had_100.exists_iterate_stable_prime_subset p q t).exists_geometric_bound_of_generators ℓ = Had_100.exists_iterate_stable_prime_subset (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) t := 
  (congrArg Subtype.val (Had_100.segment_apply p q ht ℓ)).trans
    ((congrArg Subtype.val (Had_100.segment_mem_of_unit_interval (eval_weighted_homogeneous_scale ℓ)
      (show prime_support_type A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).density_fiber_closed_convex.convex_subtype_segment _ _ ht))
theorem eventually_torus_distance_sum_le (hm : 2 ≤ m) (p q : prime_index_space A m) :
    ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 * dist (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : ultrametric_theta_torsion_criterion m =>
    exists_integral_eigenvalue_bound m ℓ.1 * dist (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ)) fun ℓ _ => mul_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ)
  rw [sum_prime_weights_mul_multiplicity hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (frame_dist_sq_eq_integral p q).symm)
  field_simp [(eigenvalue_bound_pos ℓ).ne', (valuation_coe_pos_of_ne_zero ℓ).ne'] <;> ring
def aeval_preserves_congruence (g : configuration_permutation_subgroup) (p : prime_index_space A m) : prime_index_space A m :=
  mk (fun ℓ => g • p.exists_geometric_bound_of_generators ℓ) fun ℓ => (A.density_smul ℓ.1 g _).1.trans (p.chart_gluing_eq_zero ℓ)
theorem one_action_eq (p : prime_index_space A m) : aeval_preserves_congruence 1 p = p := 
  prime_index_space.ext fun ℓ => one_smul configuration_permutation_subgroup (p.exists_geometric_bound_of_generators ℓ)
theorem paired_matrix_action_mul (g h : configuration_permutation_subgroup) (p : prime_index_space A m) : aeval_preserves_congruence (g * h) p = aeval_preserves_congruence g (aeval_preserves_congruence h p) := 
  prime_index_space.ext fun ℓ => mul_smul g h (p.exists_geometric_bound_of_generators ℓ)
instance : MulAction configuration_permutation_subgroup (prime_index_space A m) where
  smul := aeval_preserves_congruence
  one_smul := one_action_eq
  mul_smul := paired_matrix_action_mul
@[simp] theorem generator_bound_comp_mul_left (g : configuration_permutation_subgroup) (p : prime_index_space A m) (ℓ : ultrametric_theta_torsion_criterion m) :
    (g • p).exists_geometric_bound_of_generators ℓ = g • p.exists_geometric_bound_of_generators ℓ := rfl
theorem isometry_permutation_action (g : configuration_permutation_subgroup) : Isometry fun p : prime_index_space A m => g • p := 
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [prime_index_space.frame_dist_sq_eq_integral, generator_bound_comp_mul_left, _root_.dist_smul])
instance : IsIsometricSMul configuration_permutation_subgroup (prime_index_space A m) := ⟨isometry_permutation_action⟩
def exists_valuation_adapted_coordinates : prime_index_space A m := mk (fun _ => ProjectiveKobayashiChain.o) fun ℓ => (A.pl ℓ.1).map_origin_eq_zero
theorem smul_basepoint_eq (g : configuration_permutation_subgroup) : g • (exists_valuation_adapted_coordinates : prime_index_space A m) = exists_valuation_adapted_coordinates := 
  prime_index_space.ext fun ℓ => (A.density_smul ℓ.1 g ProjectiveKobayashiChain.o).2
def exists_fixed_tripotent_of_idempotent (y : A.M.F) : prime_index_space A m :=
  mk (fun ℓ => (A.pl ℓ.1).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).filtration_projection_properties _ 0).2.1
def b (y : A.M.F) (p : prime_index_space A m) : ℝ := ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 * (A.pl ℓ.1).b y (p.exists_geometric_bound_of_generators ℓ)

variable (hm : 2 ≤ m)

private theorem place_weight_smul (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).bound_smul t 0, Mri_100.scalar_action_zero]
include hm in
private theorem prime_multiplicity_square_cancel (a : ℝ) :
    ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_prime_weights_mul_multiplicity hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(valuation_coe_pos_of_ne_zero ℓ).ne'] <;> ring
include hm in
private theorem dist_fixed_tripotent_le (y y' : A.M.F) : dist (exists_fixed_tripotent_of_idempotent y : prime_index_space A m) (exists_fixed_tripotent_of_idempotent y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [prime_index_space.frame_dist_sq_eq_integral, ← prime_multiplicity_square_cancel hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).filtration_projection_properties _ _).1.trans ?_) 2) (div_nonneg (integral_eigenvalue_bound_nonneg _ _) (valuation_coe_pos_of_ne_zero ℓ).le)
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.pl ℓ.1).pairing_singleton_eq_integral y y') (valuation_coe_pos_of_ne_zero ℓ).le
include hm in
private theorem dist_basepoint_eq_cone_norm (y : A.M.F) : dist (exists_fixed_tripotent_of_idempotent y : prime_index_space A m) exists_valuation_adapted_coordinates = MetricCone.isi_100 y.exists_maximal_ideal_of_valuation := by
  refine (pow_left_inj₀ dist_nonneg (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 ?_
  rw [prime_index_space.frame_dist_sq_eq_integral, ← prime_multiplicity_square_cancel hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).dist_basepoint_eq_filtration_value _).trans ?_)
  rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, NNReal.coe_natCast]
include hm in
private theorem abs_sub_le_mul_dist (y y' : A.M.F) (p q : prime_index_space A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (eventually_torus_distance_sum_le hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).filtration_projection_properties y y').2.2.2.2 _ _ (p.chart_gluing_eq_zero ℓ)
    (q.chart_gluing_eq_zero ℓ)).trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero (A.pl ℓ.1).pairing_singleton_eq_integral y y')
    dist_nonneg)), integral_eigenvalue_bound_nonneg m ℓ.1]
include hm in
private theorem pairing_le_busemann (y z : A.M.F) : MetricCone.matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ b y (exists_fixed_tripotent_of_idempotent z : prime_index_space A m) := by
  rw [← one_mul (MetricCone.matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation), ← sum_prime_weights_mul_multiplicity hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (integral_eigenvalue_bound_nonneg _ _))
  rw [← NNReal.coe_natCast, ← MetricCone.matrix_family_bilinear_form_smul_right, ← Mri_100.filtration_value_smul]
  exact ((A.pl ℓ.1).pairing_le_and_dist_sq_le y _).1
include hm in
private theorem two_point_distance_formula (y : A.M.F) (p : prime_index_space A m) :
    dist p (exists_fixed_tripotent_of_idempotent y) ^ 2 ≤ dist p exists_valuation_adapted_coordinates ^ 2 + MetricCone.isi_100 y ^ 2 - 2 * b y p := by
  have := Mri_100.size_le_of_bounded_filtration (A.pl default).pairing_singleton_eq_integral y
  refine le_trans ?_
    (by nlinarith [MetricCone.matrix_norm_nonneg y.exists_maximal_ideal_of_valuation] : dist p exists_valuation_adapted_coordinates ^ 2 + MetricCone.isi_100 y.exists_maximal_ideal_of_valuation ^ 2 - 2 * b y p ≤ _)
  rw [prime_index_space.frame_dist_sq_eq_integral, prime_index_space.frame_dist_sq_eq_integral, ← prime_multiplicity_square_cancel hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).pairing_le_and_dist_sq_le ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.chart_gluing_eq_zero ℓ)
  rw [Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, place_weight_smul, NNReal.coe_natCast] at this
  simp only [exists_fixed_tripotent_of_idempotent, exists_valuation_adapted_coordinates, coordinate_mk]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (integral_eigenvalue_bound_nonneg _ _) (valuation_coe_pos_of_ne_zero ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.exists_geometric_bound_of_generators ℓ) * div_mul_cancel₀ (exists_integral_eigenvalue_bound m ℓ.1) (valuation_coe_pos_of_ne_zero ℓ).ne'
private theorem action_equivariant_and_weight_invariant (g : configuration_permutation_subgroup) (y : A.M.F) : (exists_fixed_tripotent_of_idempotent (g • y) : prime_index_space A m) = g • exists_fixed_tripotent_of_idempotent y := 
  prime_index_space.ext fun ℓ => (congrArg (A.pl ℓ.1).exists_fixed_tripotent_of_idempotent (A.toNormalizedMeasureAction.permutation_smul g _ y).symm).trans
    (A.action_equivariant_and_weight_invariant ℓ.1 g _ 0 ProjectiveKobayashiChain.o).1
private theorem busemann_function_condition (y : A.M.F) : Had_100.real_function_measure_condition (b y : prime_index_space A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, geodesic_coordinate_eq p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).busemann_function_condition y (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) t ht, integral_eigenvalue_bound_nonneg m ℓ.1]
private theorem busemann_basepoint_eq_zero (y : A.M.F) : b y (exists_valuation_adapted_coordinates : prime_index_space A m) = 0 := 
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).base_value_eq_zero y)
private theorem bound_smul (t : ℝ≥0) (y : A.M.F) (p : prime_index_space A m) : b (t • y) p = t * b y p := by
  simp only [b, place_weight_smul, Finset.mul_sum, mul_left_comm]
private theorem pairing_action_invariant (g : configuration_permutation_subgroup) (y : A.M.F) (p : prime_index_space A m) : b (g • y) (g • p) = b y p := 
  Finset.sum_congr rfl fun ℓ _ => congrArg (exists_integral_eigenvalue_bound m ℓ.1 * ·) (A.action_equivariant_and_weight_invariant ℓ.1 g 0 y (p.exists_geometric_bound_of_generators ℓ)).2
end prime_index_space

def exp_bound_of_based_comparison (m : ℕ) : ScaleStepHypotheses A :=
  { P := prime_index_space A m, o := .exists_valuation_adapted_coordinates, fixed_by_permutations := prime_index_space.smul_basepoint_eq, ν := prime_index_space.exists_fixed_tripotent_of_idempotent,
    b := prime_index_space.b }

theorem equivariant_radial_contraction_of_two_le {m : ℕ} (hm : 2 ≤ m) : (exp_bound_of_based_comparison A m).EquivariantRadialContraction := 
  ⟨prime_index_space.action_equivariant_and_weight_invariant, prime_index_space.dist_fixed_tripotent_le hm, prime_index_space.dist_basepoint_eq_cone_norm hm, prime_index_space.busemann_function_condition,
    prime_index_space.busemann_basepoint_eq_zero (m := m), prime_index_space.bound_smul, prime_index_space.pairing_action_invariant, prime_index_space.abs_sub_le_mul_dist hm,
    prime_index_space.pairing_le_busemann hm,
    prime_index_space.two_point_distance_formula hm⟩
end Ari_102.number_field_zeta_condition.PrimeMetricCones
