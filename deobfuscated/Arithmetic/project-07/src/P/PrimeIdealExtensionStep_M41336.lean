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

theorem irreducible_map_pow_ne_zero (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_pow_punctured_zero : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def scaled_pair_sum (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • filtration_eq_self_of_bounded (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem scaled_pair_sum_reindex_1 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • scaled_pair_sum p f z = filtration_eq_self_of_bounded (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (irreducible_map_pow_ne_zero p f) _

theorem scaled_pair_sum_filtration_bound (f : ℕ) (z : M.F) : is_bounded_integral_filtration ((p : ℝ≥0) ^ f • scaled_pair_sum p f z) (p ^ f * f) :=
  scaled_pair_sum_reindex_1 p f z ▸ bounded_integral_filtration_of_element _ _

theorem dist_approximation_le (f : ℕ) (z : M.F) : dist (scaled_pair_sum p f z) z ≤ √M.paired_integrals_eq_diagonal / p ^ f + dist z (z.prime_weight_bound_of_uniform_estimate f) := by
  have round : dist (scaled_pair_sum p f z) (z.prime_weight_bound_of_uniform_estimate f) ≤ √M.paired_integrals_eq_diagonal / p ^ f := by
    have mab_100 := Mri_100.dist_discretization_le (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.prime_weight_bound_of_uniform_estimate f)
    conv_lhs => rw [← inv_smul_smul₀ (irreducible_map_pow_ne_zero p f) (z.prime_weight_bound_of_uniform_estimate f)]
    rw [scaled_pair_sum, MetricCone.dist_smul_smul, filtration_eq_self_of_bounded, Nat.cast_mul, Nat.cast_pow, Mri_100.prime_weight_mul_1 (irreducible_map_pow_ne_zero p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact mab_100.trans_eq (one_mul _)
  linarith [dist_triangle_right (scaled_pair_sum p f z) z (z.prime_weight_bound_of_uniform_estimate f)]

theorem scaled_pair_sum_tendsto (z : M.F) : Tendsto (fun f => scaled_pair_sum p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_approximation_le p f z) ?_)
  simpa using ((tendsto_pow_punctured_zero p).const_div_atTop √M.paired_integrals_eq_diagonal).add (Mri_100.tendsto_dist_approx_zero z)

theorem scaled_pair_sum_step_mem {𝒟 : Set (PeriodPairCorrespondence M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (scaled_pair_sum p f z).step a ∈ 𝒟 := by
  rw [scaled_pair_sum, Mri_100.smul_step_bounds (inv_ne_zero (irreducible_map_pow_ne_zero p f)), filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step,
    Mri_100.smul_step_bounds (irreducible_map_pow_ne_zero p f)]
  split_ifs
  exacts [top, hz _, bot]
end ControlledDifferential

section Node
omit [Field K]
def prime_ideal_extension_step (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem derivation_mem_of_generators (N : Finset (OnePoint K)) (v : Fin N.card) : prime_ideal_extension_step N v ∈ N := (N.equivFin.symm v).2

theorem exists_projective_rep_and_value {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, prime_ideal_extension_step N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [prime_ideal_extension_step]⟩

theorem sum_prime_index {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (prime_ideal_extension_step N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem projective_minor_eq {a b : OnePoint K} (h : a ≠ b) :
    projective_point_matrix a 0 0 * projective_point_matrix b 0 1 ≠ projective_point_matrix a 0 1 * projective_point_matrix b 0 0 := by
  cases a <;> cases b <;> simp_all [projective_point_matrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure PrimePowerFiberScaling (f : ℕ) (y : OnePoint K → BoundedLieFiltration M) (D : Data_1 M N.card) : Prop where
  g : D.g = fun v => projective_point_matrix (coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (prime_ideal_extension_step N v)
  fib : ∀ s, D.exi_107.exi_113 (field_range_le_of_ratios_generate (coordinate_derivative_of_simple_root p f s)) = (p : ℝ≥0) ^ f • finite_point_modification p N y s

theorem exists_prime_power_fiber_scaling_1 (f : ℕ) {y : OnePoint K → BoundedLieFiltration M} (hy : ∀ v ∈ N, ∃ R, is_bounded_integral_filtration ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, PrimePowerFiberScaling p N f y D := by
  classical
  choose R hR using fun v => hy _ (derivation_mem_of_generators N v)
  have inj : Function.Injective fun v => coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up_specialization f) h))
  let D : Data_1 M N.card :=
    { g v := projective_point_matrix (coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v))
      det v := by rw [det_projective_point_matrix]; exact one_ne_zero
      exists_uniform_weight_relation _ _ h := projective_minor_eq (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (prime_ideal_extension_step N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← finite_modification_prime_power_smul p N y s f]
  refine (finite_point_modification_eq_data p _ _ _ D (fun v => coordinate_derivative_of_simple_root p f (prime_ideal_extension_step N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (projective_row_vanishes_iff _ _).2 rfl) fun v => by rw [ThresholdIndexedPath.up_specialization]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := exists_projective_rep_and_value hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (derivation_mem_of_generators N v)

theorem exists_prime_power_fiber_scaling (f : ℕ) (z : OnePoint K → BoundedLieFiltration M) : ∃ D, PrimePowerFiberScaling p N f (fun v => scaled_pair_sum p f (z v)) D :=
  exists_prime_power_fiber_scaling_1 p N f fun v _ => ⟨_, scaled_pair_sum_filtration_bound p f (z v)⟩

theorem tendsto_finite_point_modification {y : ℕ → OnePoint K → BoundedLieFiltration M} {z : OnePoint K → BoundedLieFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => finite_point_modification p N (y f) s) atTop (𝓝 (finite_point_modification p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_finite_modification_le p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v wed_100 => tendsto_iff_dist_tendsto_zero.1 (h v wed_100)

theorem scaled_pair_sum_converges (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K) :
    Tendsto (fun f => finite_point_modification p N (fun v => scaled_pair_sum p f (z v)) s) atTop (𝓝 (finite_point_modification p N z s)) :=
  tendsto_finite_point_modification p N (fun v _ => scaled_pair_sum_tendsto p (z v)) s

theorem filtration_steps_closed {𝒟 : Set (PeriodPairCorrespondence M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : Con_101.is_algebraic_of_mem_adjoin_1 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data_1 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.exi_107.exi_113 q).step a ∈ 𝒟)
    {z : OnePoint K → BoundedLieFiltration M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (finite_point_modification p N z s).step a ∈ 𝒟 := by
  refine (Mri_100.is_closed_step_membership closed).mem_of_tendsto (scaled_pair_sum_converges p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := exists_prime_power_fiber_scaling p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, Mri_100.smul_step_bounds (irreducible_map_pow_ne_zero p f)]
    exact scaled_pair_sum_step_mem p top bot (hz _ (derivation_mem_of_generators N v)) f _
  rw [← inv_smul_smul₀ (irreducible_map_pow_ne_zero p f) (finite_point_modification p N _ s), ← hD.fib, Mri_100.smul_step_bounds (inv_ne_zero (irreducible_map_pow_ne_zero p f))]
  exact fib D steps _ (one_point_factor_ne_zero _) _
end Ari_102.PrimeLocalAnalysis.PrimeWeights_4
