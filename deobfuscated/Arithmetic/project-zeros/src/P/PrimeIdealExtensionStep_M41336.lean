module
public import P.FinitePointModificationCongr_M12300
import P.RepresentsUltralimitScalarAction_M58294
import P.BoundedFiltration_M26432

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeWeights_4
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section ControlledDifferential
variable (p : ℕ) [Fact p.Prime]

theorem irreducible_map_pow_ne_zero (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_pow_punctured_zero : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def scaled_pair_sum (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • filtration_eq_self_of_bounded (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem scaled_pair_sum_reindex_1 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • scaled_pair_sum p f z = filtration_eq_self_of_bounded (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (irreducible_map_pow_ne_zero p f) _

theorem scaled_pair_sum_filtration_bound (f : ℕ) (z : M.F) : is_bounded_integral_filtration ((p : ℝ≥0) ^ f • scaled_pair_sum p f z) (p ^ f * f) :=
  scaled_pair_sum_reindex_1 p f z ▸ bounded_integral_filtration_of_element _ _

theorem dist_approximation_le (f : ℕ) (z : M.F) : dist (scaled_pair_sum p f z) z ≤ √M.paired_integrals_eq_diagonal / p ^ f + dist z (z.prime_weight_bound_of_uniform_estimate f) := by
  have hc := irreducible_map_pow_ne_zero p f
  refine (dist_triangle_right _ _ (z.prime_weight_bound_of_uniform_estimate f)).trans (add_le_add ?_ le_rfl)
  rw [scaled_pair_sum, filtration_eq_self_of_bounded, Nat.cast_mul, Nat.cast_pow, Mri_100.prime_weight_mul_1 hc]
  nth_rw 2 [← inv_smul_smul₀ hc (z.prime_weight_bound_of_uniform_estimate f)]
  grw [MetricCone.dist_smul_smul, dist_comm, Mri_100.dist_discretization_le]
  simp [Fin_101.weight_integral_eq_double_sum, div_eq_inv_mul]

theorem scaled_pair_sum_tendsto (z : M.F) : Tendsto (fun f => scaled_pair_sum p f z) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (dist_approximation_le p · z) ?_
  simpa using ((tendsto_const_nhds (x := √M.paired_integrals_eq_diagonal)).div_atTop (tendsto_pow_punctured_zero p)).add
    (Mri_100.tendsto_dist_approx_zero z)

theorem scaled_pair_sum_step_mem {𝒟 : Set (PeriodPairCorrespondence M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (scaled_pair_sum p f z).step a ∈ 𝒟 := by
  rw [scaled_pair_sum, Mri_100.smul_step_bounds (inv_ne_zero (irreducible_map_pow_ne_zero p f)), filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs <;> simp_all [Mri_100.smul_step_bounds (irreducible_map_pow_ne_zero p f)]
end ControlledDifferential

section Node
omit [Field K]
def prime_ideal_extension_step (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem derivation_mem_of_generators (N : Finset (OnePoint K)) (v : Fin N.card) : prime_ideal_extension_step N v ∈ N := (N.equivFin.symm v).2

theorem exists_projective_rep_and_value {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, prime_ideal_extension_step N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [prime_ideal_extension_step]⟩

theorem sum_prime_index {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (prime_ideal_extension_step N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem projective_minor_eq {a b : OnePoint K} (h : a ≠ b) :
    projective_point_matrix a 0 0 * projective_point_matrix b 0 1 ≠ projective_point_matrix a 0 1 * projective_point_matrix b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all [projective_point_matrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure PrimePowerFiberScaling (f : ℕ) (y : OnePoint K → BoundedLieFiltration M) (D : Data_1 M N.card) : Prop where
  g : D.g = fun v => projective_point_matrix (coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (prime_ideal_extension_step N v)
  fib : ∀ s, D.exi_107.exi_113 (field_range_le_of_ratios_generate (coordinate_derivative_of_simple_root p f s)) = (p : ℝ≥0) ^ f • finite_point_modification p N y s

theorem exists_prime_power_fiber_scaling_1 (f : ℕ) {y : OnePoint K → BoundedLieFiltration M} (hy : ∀ v ∈ N, ∃ R, is_bounded_integral_filtration ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, PrimePowerFiberScaling p N f y D := by
  classical
  choose! R hR using hy
  let D : Data_1 M N.card :=
    { g := fun v => projective_point_matrix (coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v))
      det := fun v => by simp [det_projective_point_matrix]
      exists_uniform_weight_relation := fun v w hvw => projective_minor_eq fun h => hvw <| N.equivFin.symm.injective <|
        Subtype.val_injective (Function.LeftInverse.injective ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up_specialization f) h)
      z := fun v => (p : ℝ≥0) ^ f • y (prime_ideal_extension_step N v)
      R := fun v => R (prime_ideal_extension_step N v)
      int := fun v => hR _ (derivation_mem_of_generators N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← finite_modification_prime_power_smul]
  refine (finite_point_modification_eq_data (p := p) (N := N.image (coordinate_derivative_of_simple_root p f))
    (z := fun v => (p : ℝ≥0) ^ f • y ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up f v)) (s := coordinate_derivative_of_simple_root p f s) D
    (fun v => coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v)) (fun w => ?_) (fun v => ?_) (fun v => ?_)).symm
  · aesop (add safe forward exists_projective_rep_and_value, safe derivation_mem_of_generators)
  · exact (projective_row_vanishes_iff _ _).2 rfl
  · rw [ThresholdIndexedPath.up_specialization]

theorem exists_prime_power_fiber_scaling (f : ℕ) (z : OnePoint K → BoundedLieFiltration M) : ∃ D, PrimePowerFiberScaling p N f (fun v => scaled_pair_sum p f (z v)) D :=
  exists_prime_power_fiber_scaling_1 p N f fun v _ => ⟨_, scaled_pair_sum_filtration_bound p f (z v)⟩

theorem tendsto_finite_point_modification {y : ℕ → OnePoint K → BoundedLieFiltration M} {z : OnePoint K → BoundedLieFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => finite_point_modification p N (y f) s) atTop (𝓝 (finite_point_modification p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => dist_finite_modification_le p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v wed_100 => (tendsto_iff_dist_tendsto_zero.1 (h v wed_100))

theorem scaled_pair_sum_converges (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K) :
    Tendsto (fun f => finite_point_modification p N (fun v => scaled_pair_sum p f (z v)) s) atTop (𝓝 (finite_point_modification p N z s)) :=
  tendsto_finite_point_modification p N (fun v _ => scaled_pair_sum_tendsto p (z v)) s

theorem filtration_steps_closed {𝒟 : Set (PeriodPairCorrespondence M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : Con_101.is_algebraic_of_mem_adjoin_1 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data_1 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.exi_107.exi_113 q).step a ∈ 𝒟)
    {z : OnePoint K → BoundedLieFiltration M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (finite_point_modification p N z s).step a ∈ 𝒟 := by
  refine (Mri_100.is_closed_step_membership closed).mem_of_tendsto (scaled_pair_sum_converges p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := exists_prime_power_fiber_scaling p N f z
  have hc := irreducible_map_pow_ne_zero p f
  rw [← inv_smul_smul₀ hc (finite_point_modification p N _ s), ← hD.fib, Mri_100.smul_step_bounds (inv_ne_zero hc)]
  refine fib D (fun v c => ?_) _ (one_point_factor_ne_zero _) _
  rw [hD.z, Mri_100.smul_step_bounds hc]
  exact scaled_pair_sum_step_mem p top bot (hz _ (derivation_mem_of_generators N v)) f _
end Ari_102.PrimeLocalAnalysis.PrimeWeights_4
