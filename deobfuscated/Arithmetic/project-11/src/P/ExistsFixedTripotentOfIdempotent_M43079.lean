module

public import P.AevalPreservesCongruence_M20071
import P.NormKroneckerEqMul_M07387

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeMetricCones
open ResidueDerivationData (ultrametric_theta_torsion_criterion)

def exists_integral_eigenvalue_bound (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem integral_eigenvalue_bound_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ exists_integral_eigenvalue_bound m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem valuation_coe_pos_of_ne_zero {m : ℕ} (ℓ : ultrametric_theta_torsion_criterion m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem eigenvalue_bound_pos {m : ℕ} (ℓ : ultrametric_theta_torsion_criterion m) : 0 < exists_integral_eigenvalue_bound m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem sum_prime_weights_mul_multiplicity {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (ultrametric_theta_torsion_criterion m) fun ℓ => exists_integral_eigenvalue_bound m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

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
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).compact_chart_density_gluing n = 0} := ⟨A.pointwise_refl ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : ultrametric_theta_torsion_criterion m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).compact_chart_density_gluing (n ℓ) = 0) : prime_index_space A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_zero_fiber (h ℓ)⟩ : prime_support_type A ℓ.1)
@[simp] theorem coordinate_mk (n : ∀ ℓ : ultrametric_theta_torsion_criterion m, A.X ℓ.1) (h) (ℓ : ultrametric_theta_torsion_criterion m) : (mk n h).exists_geometric_bound_of_generators ℓ = n ℓ := rfl
theorem ext {p q : prime_index_space A m} (h : ∀ ℓ, p.exists_geometric_bound_of_generators ℓ = q.exists_geometric_bound_of_generators ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem frame_dist_sq_eq_integral (p q : prime_index_space A m) :
    dist p q ^ 2 = ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1 * dist (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ)).le, ← mul_pow]
  rfl

theorem geodesic_coordinate_eq (p q : prime_index_space A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : ultrametric_theta_torsion_criterion m) :
    (Had_100.exists_iterate_stable_prime_subset p q t).exists_geometric_bound_of_generators ℓ = Had_100.exists_iterate_stable_prime_subset (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) t :=
  (congrArg Subtype.val ((Had_100.segment_apply p q ht ℓ).trans 
    (Had_100.segment_mem_of_unit_interval (eval_weighted_homogeneous_scale ℓ) (X := prime_support_type A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).density_fiber_closed_convex.convex_subtype_segment _ _ ht)

theorem eventually_torus_distance_sum_le (hm : 2 ≤ m) (p q : prime_index_space A m) :
    ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 * dist (p.exists_geometric_bound_of_generators ℓ) (q.exists_geometric_bound_of_generators ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [frame_dist_sq_eq_integral, ← one_mul (∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1 * _), ← sum_prime_weights_mul_multiplicity hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(valuation_coe_pos_of_ne_zero ℓ).ne']

def aeval_preserves_congruence (g : configuration_permutation_subgroup) (p : prime_index_space A m) : prime_index_space A m :=
  mk (fun ℓ => g • p.exists_geometric_bound_of_generators ℓ) fun ℓ => (A.density_smul ℓ.1 g _).1.trans (p.chart_gluing_eq_zero ℓ)
theorem one_action_eq (p : prime_index_space A m) : aeval_preserves_congruence 1 p = p := ext fun ℓ => one_smul _ (p.exists_geometric_bound_of_generators ℓ)
theorem paired_matrix_action_mul (g h : configuration_permutation_subgroup) (p : prime_index_space A m) : aeval_preserves_congruence (g * h) p = aeval_preserves_congruence g (aeval_preserves_congruence h p) := ext fun ℓ => mul_smul g h (p.exists_geometric_bound_of_generators ℓ)
instance : MulAction configuration_permutation_subgroup (prime_index_space A m) where
  smul := aeval_preserves_congruence
  one_smul := one_action_eq
  mul_smul := paired_matrix_action_mul
@[simp] theorem generator_bound_comp_mul_left (g : configuration_permutation_subgroup) (p : prime_index_space A m) (ℓ : ultrametric_theta_torsion_criterion m) : (g • p).exists_geometric_bound_of_generators ℓ = g • p.exists_geometric_bound_of_generators ℓ := rfl
theorem isometry_permutation_action (g : configuration_permutation_subgroup) : Isometry fun p : prime_index_space A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, frame_dist_sq_eq_integral, frame_dist_sq_eq_integral]
  simp only [generator_bound_comp_mul_left, dist_smul]
instance : IsIsometricSMul configuration_permutation_subgroup (prime_index_space A m) := ⟨isometry_permutation_action⟩
def exists_valuation_adapted_coordinates : prime_index_space A m := mk (fun _ => ProjectiveKobayashiChain.o) fun ℓ => (A.pl ℓ.1).map_origin_eq_zero
theorem smul_basepoint_eq (g : configuration_permutation_subgroup) : g • (exists_valuation_adapted_coordinates : prime_index_space A m) = exists_valuation_adapted_coordinates := ext fun ℓ => (A.density_smul ℓ.1 g ProjectiveKobayashiChain.o).2
def exists_fixed_tripotent_of_idempotent (y : A.M.F) : prime_index_space A m :=
  mk (fun ℓ => (A.pl ℓ.1).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).filtration_projection_properties _ 0).2.1
def b (y : A.M.F) (p : prime_index_space A m) : ℝ := ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 * (A.pl ℓ.1).b y (p.exists_geometric_bound_of_generators ℓ)

variable (hm : 2 ≤ m)

private theorem place_weight_smul (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).bound_smul t 0, Mri_100.scalar_action_zero]

include hm in
private theorem prime_multiplicity_square_cancel (a : ℝ) :
    ∑ ℓ : ultrametric_theta_torsion_criterion m, exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_prime_weights_mul_multiplicity hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(valuation_coe_pos_of_ne_zero ℓ).ne']

include hm in
private theorem dist_fixed_tripotent_le (y y' : A.M.F) : dist (exists_fixed_tripotent_of_idempotent y : prime_index_space A m) (exists_fixed_tripotent_of_idempotent y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [frame_dist_sq_eq_integral, ← prime_multiplicity_square_cancel hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ)).le
  exact (((A.pl ℓ.1).filtration_projection_properties _ _).1.trans (Mri_100.dist_normalize_le_of_zero (A.pl ℓ.1).pairing_singleton_eq_integral _ _)).trans_eq (MetricCone.dist_smul_smul _ y y')

include hm in
private theorem dist_basepoint_eq_cone_norm (y : A.M.F) : dist (exists_fixed_tripotent_of_idempotent y : prime_index_space A m) exists_valuation_adapted_coordinates = MetricCone.isi_100 y.exists_maximal_ideal_of_valuation := by
  rw [← sq_eq_sq₀ dist_nonneg (MetricCone.matrix_norm_nonneg _), frame_dist_sq_eq_integral, ← prime_multiplicity_square_cancel hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [exists_fixed_tripotent_of_idempotent, exists_valuation_adapted_coordinates, coordinate_mk, Place_1.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul, NNReal.coe_natCast]

include hm in
private theorem abs_sub_le_mul_dist (y y' : A.M.F) (p q : prime_index_space A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (eventually_torus_distance_sum_le hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (integral_eigenvalue_bound_nonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).filtration_projection_properties y y').2.2.2.2 _ _ (p.chart_gluing_eq_zero ℓ) (q.chart_gluing_eq_zero ℓ))).trans
    (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero (A.pl ℓ.1).pairing_singleton_eq_integral _ _) dist_nonneg)

include hm in
private theorem pairing_le_busemann (y z : A.M.F) : MetricCone.matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ b y (exists_fixed_tripotent_of_idempotent z : prime_index_space A m) := by
  rw [← one_mul (MetricCone.matrix_family_bilinear_form _ _), ← sum_prime_weights_mul_multiplicity hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h_loc_17216 := ((A.pl ℓ.1).pairing_le_and_dist_sq_le y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at h_loc_17216
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h_loc_17216 (integral_eigenvalue_bound_nonneg _ _)

include hm in
private theorem two_point_distance_formula (y : A.M.F) (p : prime_index_space A m) :
    dist p (exists_fixed_tripotent_of_idempotent y) ^ 2 ≤ dist p exists_valuation_adapted_coordinates ^ 2 + MetricCone.isi_100 y ^ 2 - 2 * b y p := by
  rw [frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, ← prime_multiplicity_square_cancel hm (MetricCone.isi_100 y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h_loc_17216 := ((A.pl ℓ.1).pairing_le_and_dist_sq_le ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.chart_gluing_eq_zero ℓ)
  have exists_maximal_ideal_of_valuation := pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _)
    (Mri_100.size_le_of_bounded_filtration (A.pl ℓ.1).pairing_singleton_eq_integral ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [place_weight_smul, NNReal.coe_natCast] at h_loc_17216
  rw [MetricCone.gauss_valuation_smul, NNReal.coe_natCast] at exists_maximal_ideal_of_valuation
  refine (mul_le_mul_of_nonneg_left (h_loc_17216.trans (sub_le_sub_right (add_le_add_right exists_maximal_ideal_of_valuation _) _))
    (div_pos (eigenvalue_bound_pos ℓ) (valuation_coe_pos_of_ne_zero ℓ)).le).trans_eq ?_
  simp only [exists_valuation_adapted_coordinates, coordinate_mk]
  field_simp [(valuation_coe_pos_of_ne_zero ℓ).ne']

private theorem action_equivariant_and_weight_invariant (g : configuration_permutation_subgroup) (y : A.M.F) : (exists_fixed_tripotent_of_idempotent (g • y) : prime_index_space A m) = g • exists_fixed_tripotent_of_idempotent y := ext fun ℓ => by
  refine Eq.trans ?_ (A.action_equivariant_and_weight_invariant ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 ProjectiveKobayashiChain.o).1
  rw [NormalizedMeasureAction.permutation_smul]
  rfl

private theorem busemann_function_condition (y : A.M.F) : Had_100.real_function_measure_condition (b y : prime_index_space A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, geodesic_coordinate_eq _ _ ht, mul_left_comm _ (exists_integral_eigenvalue_bound m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).busemann_function_condition y _ _ t ht) (integral_eigenvalue_bound_nonneg _ _)

private theorem busemann_basepoint_eq_zero (y : A.M.F) : b y (exists_valuation_adapted_coordinates : prime_index_space A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).base_value_eq_zero y)

private theorem bound_smul (t : ℝ≥0) (y : A.M.F) (p : prime_index_space A m) : b (t • y) p = t * b y p := by
  simp only [b, place_weight_smul, Finset.mul_sum, mul_left_comm]

private theorem pairing_action_invariant (g : configuration_permutation_subgroup) (y : A.M.F) (p : prime_index_space A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.action_equivariant_and_weight_invariant ℓ.1 g 0 y _).2
end prime_index_space

def exp_bound_of_based_comparison (m : ℕ) : ScaleStepHypotheses A :=
  { P := prime_index_space A m, o := .exists_valuation_adapted_coordinates, fixed_by_permutations := prime_index_space.smul_basepoint_eq, ν := prime_index_space.exists_fixed_tripotent_of_idempotent, b := prime_index_space.b }

theorem equivariant_radial_contraction_of_two_le {m : ℕ} (hm : 2 ≤ m) : (exp_bound_of_based_comparison A m).EquivariantRadialContraction where
  map_smul_1 := prime_index_space.action_equivariant_and_weight_invariant
  dist_map_le_1 := prime_index_space.dist_fixed_tripotent_le hm
  dist_origin := prime_index_space.dist_basepoint_eq_cone_norm hm
  busemann_function_condition := prime_index_space.busemann_function_condition
  busemann_basepoint_eq_zero := prime_index_space.busemann_basepoint_eq_zero (A := A) (m := m)
  bound_smul := prime_index_space.bound_smul
  pairing_smul_invariant := prime_index_space.pairing_action_invariant
  abs_sub_le_mul_dist := prime_index_space.abs_sub_le_mul_dist hm
  pairing_le_busemann := prime_index_space.pairing_le_busemann hm
  dist_sq_le := prime_index_space.two_point_distance_formula hm

end Ari_102.number_field_zeta_condition.PrimeMetricCones
