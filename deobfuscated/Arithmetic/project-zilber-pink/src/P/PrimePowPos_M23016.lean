module
public import P.FinitePointModificationCongr_M12300
public import P.Measure_Poly_M35400
import P.TendstoConeAdd_M16614

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform PrimeWeights_4
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)

omit [Infinite K] in
private theorem prime_pow_pos (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (irreducible_map_pow_ne_zero p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem pow_add_smul_eq_iterated (f : ℕ) (x : BoundedLieFiltration M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem finite_modification_integrality {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (s') :
    isi_100 (finite_point_modification p N z s) ≤ isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s') := by
  have key : ∀ f, isi_100 (finite_point_modification p N (fun v => scaled_pair_sum p f (z v)) s) ≤
      isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (scaled_pair_sum p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := exists_prime_power_fiber_scaling p N f z
    obtain ⟨D', hD'⟩ := exists_prime_power_fiber_scaling_1 p N f (y := fun v => d.adjoint_sub_eq_smul_imaginary_unit (scaled_pair_sum p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.action_smul]; exact PrimeWeights_4.adjoint_preserves_filtration d (scaled_pair_sum_filtration_bound p f (z v))⟩
    have h := integral_weight_le d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.action_smul])
      _ _ (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p f s)) (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p f s'))
    rw [hD.fib, hD'.fib, gauss_valuation_smul, gauss_valuation_smul] at h
    exact le_of_mul_le_mul_left h (prime_pow_pos p f)
  have cn : Continuous (isi_100 : BoundedLieFiltration M → ℝ) := continuous_id.dist continuous_const
  have h_cont_50 : Continuous (isi_100 : BoundedLieFiltration M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (scaled_pair_sum_converges p N z s)
  have hi := (h_cont_50.tendsto _).comp (tendsto_finite_point_modification p N (y := fun f v => d.adjoint_sub_eq_smul_imaginary_unit (scaled_pair_sum p f (z v)))
    (fun v _ => (d.action_map_lipschitz.continuous.tendsto _).comp (scaled_pair_sum_tendsto p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem weighted_condition_finite_modification {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) :
    Mri_100.weighted_witt_matrix_condition n n' (finite_point_modification p N z s) := fun a =>
  filtration_steps_closed p N (𝒟 := {S | Mri_100.filtration_pair_compatible_1 n n' S}) hn.compatible_pair_lattice_closure.2.1 hn.compatible_pair_lattice_closure.1
    hn.compatible_pair_lattice_closure.2.2.2.2 (fun D hD q hq b =>
        weighted_pair_property n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem step_comp_of_iff {φ : ℝ → ℝ} (h : Mri_100.ThresholdIndexedPath φ) (x : BoundedLieFiltration M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (Mri_100.comp φ h x).step a = x.step c := by
  rw [Mri_100.comp_step]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem polynomial_backward_orbit_neg_conj {φ : ℝ → ℝ} (h : Mri_100.ThresholdIndexedPath φ) : Mri_100.ThresholdIndexedPath fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.finrank_span_aeval_le.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem floor_backward_orbit : Mri_100.ThresholdIndexedPath fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem weighted_norm_smul_2 (t : ℝ≥0) : Mri_100.ThresholdIndexedPath fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem clamp_orbit (A : ℝ≥0) : Mri_100.ThresholdIndexedPath fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem modular_transition_eq_comp (x : BoundedLieFiltration M) : x.modular_transition 1 0 one_pos = Mri_100.comp _ floor_backward_orbit x :=
  Mri_100.ext (funext fun a => by
    rw [Mri_100.rounded_filtration_step, step_comp_of_iff _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem pow_add_mul_div_cancel (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := irreducible_map_pow_ne_zero p f
  rw [pow_add]
  field_simp

private theorem finite_sum_scaled_translation {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    finite_point_modification p N (fun v => scaled_pair_sum p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n) s =
      finite_point_modification p N (fun v => scaled_pair_sum p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n := by
  have l₁ := weighted_norm_smul_2 ((p : ℝ≥0) ^ f)
  have l₂ := clamp_orbit ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • scaled_pair_sum p f n = Mri_100.comp _ floor_backward_orbit (Mri_100.comp _ l₂ (Mri_100.comp _ l₁ n)) := by
    rw [scaled_pair_sum_reindex_1, filtration_eq_self_of_bounded, modular_transition_eq_comp, Mri_100.prime_weight_eq_comp _ l₂, Mri_100.smul_eq_comp _ l₁]
  have o₁ := hn.comp _ l₁ (polynomial_backward_orbit_neg_conj l₁)
  have o₂ := o₁.comp _ l₂ (polynomial_backward_orbit_neg_conj l₂)
  have adj_100 := o₂.comp _ floor_backward_orbit (polynomial_backward_orbit_neg_conj floor_backward_orbit)
  rw [← e] at adj_100
  let c : CoreHypotheses M := ⟨_, _, p ^ f * f, adj_100, scaled_pair_sum_filtration_bound p f n⟩
  have sub : ∀ S, Mri_100.filtration_pair_compatible_1 n n' S → Mri_100.filtration_pair_compatible_1 c.z c.z' S := fun S hS => by
    show Mri_100.filtration_pair_compatible_1 ((p : ℝ≥0) ^ f • scaled_pair_sum p f n) _ S
    rw [e]
    exact o₂.filtration_pair_compatible_comp _ _ (polynomial_backward_orbit_neg_conj floor_backward_orbit)
      (o₁.filtration_pair_compatible_comp _ _ (polynomial_backward_orbit_neg_conj l₂) (hn.filtration_pair_compatible_comp _ _ (polynomial_backward_orbit_neg_conj l₁) hS))
  have exists_unimodular_congr_lower_bound_of_diag : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition c.z c.z' (scaled_pair_sum p f (z v)) := fun v wed_100 a =>
    scaled_pair_sum_step_mem p (𝒟 := {S | Mri_100.filtration_pair_compatible_1 c.z c.z' S}) adj_100.compatible_pair_lattice_closure.2.1
        adj_100.compatible_pair_lattice_closure.1
      (fun b => sub _ (hk v wed_100 b)) f a
  have specialize_coefficients : ∀ v, (p : ℝ≥0) ^ (f + f) • (scaled_pair_sum p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n) =
      (p : ℝ≥0) ^ (f + f) • scaled_pair_sum p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • scaled_pair_sum p f n)
    rw [smul_metric_cone_box, smul_smul, smul_smul, pow_add_mul_div_cancel]
  obtain ⟨D, hD⟩ := exists_prime_power_fiber_scaling_1 p N (f + f) (y := fun v => scaled_pair_sum p f (z v)) fun v _ =>
    ⟨_, by rw [pow_add_smul_eq_iterated]; exact (scaled_pair_sum_filtration_bound p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := exists_prime_power_fiber_scaling_1 p N (f + f)
    (y := fun v => scaled_pair_sum p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n) fun v _ =>
    ⟨_, by rw [specialize_coefficients, pow_add_smul_eq_iterated]; exact ((scaled_pair_sum_filtration_bound p f (z v)).smul
        _).box ((scaled_pair_sum_filtration_bound p f n).smul _)⟩
  have box := finite_fiber_data_eq c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.adj_100.weighted_matrix_condition_smul_2 (exists_unimodular_congr_lower_bound_of_diag _ (derivation_mem_of_generators N v)) _)
    (fun v => m (prime_ideal_extension_step N v)) (fun v => by rw [hD'.z v, hD.z v]; exact specialize_coefficients _) _
        (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine int_smul_matrix_cancel (irreducible_map_pow_ne_zero p (f + f)) ?_
  rw [box, smul_metric_cone_box]
  congr 1
  have hs : ∑ v, ((m (prime_ideal_extension_step N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := sum_prime_index N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • scaled_pair_sum p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, pow_add_mul_div_cancel]

theorem finite_modification_add_smul {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    finite_point_modification p N (fun v => z v ⊞₂ a v • n) s = finite_point_modification p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := tendsto_finite_point_modification p N (y := fun f v => scaled_pair_sum p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • scaled_pair_sum p f n) (fun v _ => PrimeWeights_4.tendsto_cone_add
    (scaled_pair_sum_tendsto p (z v)) (PrimeWeights_4.tendsto_smul (tendsto_floor_div_prime_pow p (a v)) (scaled_pair_sum_tendsto p n))) s
  have rhs := PrimeWeights_4.tendsto_cone_add (scaled_pair_sum_converges p N z s) (PrimeWeights_4.tendsto_smul
    (tendsto_finsetSum N fun v _ => tendsto_floor_div_prime_pow p (a v)) (scaled_pair_sum_tendsto p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (finite_sum_scaled_translation p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem prime_power_scaled_coordinate {𝒱 : Set (PeriodPairCorrespondence M)} {y : OnePoint K → BoundedLieFiltration M}
    (hy : ∀ v ∈ N, ∀ a, int_102.GeneratedSublattice 𝒱 Unit ((y v).step a)) {f : ℕ} {D : Data_1 M N.card}
        (hD : PrimePowerFiberScaling p N f (fun v => scaled_pair_sum p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    int_102.GeneratedSublattice 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, Mri_100.smul_step_bounds (irreducible_map_pow_ne_zero p f)]
  exact scaled_pair_sum_step_mem p (𝒟 := {S | int_102.GeneratedSublattice 𝒱 Unit S}) (int_102.GeneratedSublattice.top Unit) (int_102.GeneratedSublattice.bot Unit)
    (hy _ (derivation_mem_of_generators N v)) f _

theorem finite_sum_add_of_compatible {𝒰 𝒰' : Set (PeriodPairCorrespondence M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, int_102.GeneratedSublattice 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, int_102.GeneratedSublattice 𝒰' Unit ((z' v).step a)) :
    finite_point_modification p N (fun v => z v ⊞₂ z' v) s = finite_point_modification p N z s ⊞₂ finite_point_modification p N z' s := by
  have key : ∀ f, finite_point_modification p N (fun v => scaled_pair_sum p f (z v) ⊞₂ scaled_pair_sum p f (z' v)) s =
      finite_point_modification p N (fun v => scaled_pair_sum p f (z v)) s ⊞₂ finite_point_modification p N (fun v => scaled_pair_sum p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := exists_prime_power_fiber_scaling p N f z
    obtain ⟨E', hle_121⟩ := exists_prime_power_fiber_scaling p N f z'
    obtain ⟨E'', h_loc_129⟩ := exists_prime_power_fiber_scaling_1 p N f
        (y := fun v => scaled_pair_sum p f (z v) ⊞₂ scaled_pair_sum p f (z' v)) fun v _ =>
      ⟨_, by rw [smul_metric_cone_box]; exact (scaled_pair_sum_filtration_bound p f (z v)).box (scaled_pair_sum_filtration_bound p f (z' v))⟩
    have sum := weighted_atlas_transform.add h E E' E'' (prime_power_scaled_coordinate p N hz hE) (prime_power_scaled_coordinate p N hz' hle_121)
      ⟨hle_121.g.trans hE.g.symm, h_loc_129.g.trans hE.g.symm⟩
          (fun v => by rw [h_loc_129.z, hE.z, hle_121.z, smul_metric_cone_box])
      _ (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p f s))
    rw [h_loc_129.fib, hE.fib, hle_121.fib, ← smul_metric_cone_box] at sum
    exact int_smul_matrix_cancel (irreducible_map_pow_ne_zero p f) sum
  exact tendsto_nhds_unique (tendsto_finite_point_modification p N
      (fun v _ => PrimeWeights_4.tendsto_cone_add (scaled_pair_sum_tendsto p (z v))
      (scaled_pair_sum_tendsto p (z' v))) s)
    ((PrimeWeights_4.tendsto_cone_add (scaled_pair_sum_converges p N z s) (scaled_pair_sum_converges p N z' s)).congr
        fun f => (key f).symm)

end Ari_102.PrimeLocalAnalysis
