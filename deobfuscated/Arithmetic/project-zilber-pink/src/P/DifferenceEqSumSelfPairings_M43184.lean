module

public import P.ExistsFiniteFiberOffExceptionalSet_M79506

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → BoundedLieFiltration M} {d m : ℝ} {φ w η : scalar_extension_condition_1 p M}

theorem single_depth_weight_difference_bound {s : OnePoint K} {z z' : BoundedLieFiltration M} {ξ : scalar_extension_condition_1 p M}
    (h : dist z z' ^ 2 + isi_100 ξ ^ 2 ≤ 2 * (TranscendentalParameter.estimate_of_single_depth_weight s z' ξ - TranscendentalParameter.estimate_of_single_depth_weight s z ξ)) (η : scalar_extension_condition_1 p M) :
    matrix_family_bilinear_form ξ η ≤ TranscendentalParameter.estimate_of_single_depth_weight s z' η - TranscendentalParameter.estimate_of_single_depth_weight s z η := by
  have e : √(dist z z' ^ 2 + isi_100 ξ ^ 2 - 2 * (TranscendentalParameter.estimate_of_single_depth_weight s z' ξ - TranscendentalParameter.estimate_of_single_depth_weight s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using TranscendentalParameter.single_depth_weight_difference_ge ξ η s z z'

theorem growth_filtration_nonpos (h₀ : isi_100 (linear_relation_space p N z₀) = 0) (hη : η.transcendental_parameter_condition) : TranscendentalParameter.PolynomialGrowthFiltration N z₀ η ≤ 0 := by
  have := MetricCone.abs_bilinear_form_le_1 η (linear_relation_space p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(transcendental_submodule_condition p N z₀).le η hη, le_abs_self (matrix_family_bilinear_form η (linear_relation_space p N z₀))]

theorem depth_weight_difference_bound (N : Finset (OnePoint K)) (x y : OnePoint K → BoundedLieFiltration M) (η : scalar_extension_condition_1 p M) :
    TranscendentalParameter.PolynomialGrowthFiltration N x η - TranscendentalParameter.PolynomialGrowthFiltration N y η = ∑ v ∈ N, (TranscendentalParameter.estimate_of_single_depth_weight v (x v) η - TranscendentalParameter.estimate_of_single_depth_weight v (y v) η) := by
  rw [TranscendentalParameter.PolynomialGrowthFiltration, TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_sub_distrib]
  ring

theorem depth_weight_lower_bound (hw : FiberDegreeCompatibility N y m w) {v} (wed_100 : v ∈ N) (z : BoundedLieFiltration M) :
    m ^ 2 - dist (y v) z * m ≤ TranscendentalParameter.estimate_of_single_depth_weight v z w := by
  have := TranscendentalParameter.weight_sub_le_dist_mul_sqrt w v (y v) z
  rw [hw.con v wed_100, hw.norm] at this
  linarith

theorem scaled_pairing_le_depth_weight (hw : FiberDegreeCompatibility N y m w) {v} (wed_100 : v ∈ N) (hn : isi_100 (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : scalar_extension_condition_1 p M) : θ * matrix_family_bilinear_form w η ≤ TranscendentalParameter.estimate_of_single_depth_weight v (θ • y v) η := by
  have hc := TranscendentalParameter.depth_weight_measure_condition w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [MetricCone.geodesic_eq_weighted_pair _ _ ⟨θ.coe_nonneg, hθ⟩, MetricCone.smul_zero_1, MetricCone.zero_box_add_1,
    Real.toNNReal_coe, TranscendentalParameter.estimate_zero, hw.con v wed_100, mul_zero, zero_add] at hc
  have := single_depth_weight_difference_bound (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (MetricCone.gauss_valuation_smul θ (y v)).trans (by rw [hn]),
      MetricCone.gauss_valuation_smul, hw.norm,
      TranscendentalParameter.single_depth_weight_smul, TranscendentalParameter.single_depth_weight_smul, TranscendentalParameter.estimate_zero]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [MetricCone.bilinear_form_smul_left, TranscendentalParameter.estimate_zero, sub_zero] at this

structure PeriodicAffineRelations (N : Finset (OnePoint K)) (z₀ x : OnePoint K → BoundedLieFiltration M) (d : ℝ) (φ : scalar_extension_condition_1 p M) :
    Prop where
  map_aeval_eq_aeval_map_of_compatible : isi_100 (linear_relation_space p N z₀) = 0
  nonproportional_of_distinct_unit_residues : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.transcendental_parameter_condition
  norm : isi_100 φ = d
  deg : TranscendentalParameter.PolynomialGrowthFiltration N z₀ φ = 0
  slope : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (x v) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ = d ^ 2

theorem exists_small_top_component_ne_zero (hN : 0 < N.card) (h₀ : isi_100 (linear_relation_space p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : isi_100 (linear_relation_space p N x) = N.card * d) :
    ∃ φ : scalar_extension_condition_1 p M, PeriodicAffineRelations N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := transcendental_submodule_condition p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • linear_relation_space p N x with hφ
  have hn : isi_100 φ = d := by rw [hφ, MetricCone.gauss_valuation_smul, hS]; push_cast; field_simp
  have hx : TranscendentalParameter.PolynomialGrowthFiltration N x φ = N.card * d ^ 2 := by
    rw [hφ, TranscendentalParameter.polynomial_growth_smul, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (x v) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ ≤ d ^ 2 := fun v wed_100 => by
    have := TranscendentalParameter.weight_sub_le_dist_mul_sqrt φ v (x v) (z₀ v)
    rwa [dist_comm, hd v wed_100, hn, ← sq] at this
  have e := depth_weight_difference_bound N x z₀ φ
  have h0 := growth_filtration_nonpos h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace PeriodicAffineRelations
variable (h : PeriodicAffineRelations N z₀ x d φ)
include h

theorem difference_eq_sum_self_pairings {v} (wed_100 : v ∈ N) (η : scalar_extension_condition_1 p M) :
    matrix_family_bilinear_form φ η ≤ TranscendentalParameter.estimate_of_single_depth_weight v (x v) η - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) η :=
  single_depth_weight_difference_bound (by rw [h.nonproportional_of_distinct_unit_residues v wed_100, h.norm, h.slope v wed_100]; linarith) η

private theorem linear_relation_space_eq_scaled_form {z : OnePoint K → BoundedLieFiltration M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ TranscendentalParameter.estimate_of_single_depth_weight v (z v) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ) : linear_relation_space p N z = (N.card * θ) • φ := by
  have H := transcendental_submodule_condition p N z
  have hn := MetricCone.matrix_norm_nonneg (linear_relation_space p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v wed_100 => (TranscendentalParameter.weight_sub_le_dist_mul_sqrt (linear_relation_space p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v wed_100).1 hn)
  have s2 := Finset.sum_le_sum fun v wed_100 => (hz v wed_100).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : isi_100 (linear_relation_space p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ MetricCone.matrix_norm_nonneg φ), depth_weight_difference_bound N z z₀ (linear_relation_space p N z),
      growth_filtration_nonpos h.map_aeval_eq_aeval_map_of_compatible H.fin]
  refine (H.eq_of_le_of_coatom (h.fin.smul _) ?_).symm
  rw [TranscendentalParameter.polynomial_growth_smul, MetricCone.gauss_valuation_smul, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ TranscendentalParameter.PolynomialGrowthFiltration N z φ by
    linarith [h.deg, depth_weight_difference_bound N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem geodesic_relation_eq_smul {θ : ℝ≥0} (hθ : θ ≤ 1) :
    linear_relation_space p N (fun v => exists_iterate_stable_prime_subset (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.linear_relation_space_eq_scaled_form fun v wed_100 => ⟨?_, ?_⟩
  · have := dist_sq_geodesic_le (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.nonproportional_of_distinct_unit_residues v wed_100] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ MetricCone.matrix_norm_nonneg φ)) two_ne_zero).1 (by linarith)
  · have := TranscendentalParameter.depth_weight_measure_condition φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (TranscendentalParameter.estimate_of_single_depth_weight v (x v) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v wed_100]
    simp only at this
    linarith

theorem equidistant_geodesic_bound (hN : 0 < N.card) (hw : FiberDegreeCompatibility N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * matrix_family_bilinear_form w φ + θ * d ^ 2 := by
  have H := (transcendental_submodule_condition p N fun v => exists_iterate_stable_prime_subset (z₀ v) (x v) θ).le w hw.fin
  rw [h.geodesic_relation_eq_smul hθ, MetricCone.matrix_family_bilinear_form_smul_right, TranscendentalParameter.PolynomialGrowthFiltration, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * TranscendentalParameter.estimate_of_single_depth_weight v (exists_iterate_stable_prime_subset (z₀ v) (x v) θ) w := fun v wed_100 => by
    have h1 := dist_sq_geodesic_le (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v wed_100, hr v wed_100, h.nonproportional_of_distinct_unit_residues v wed_100] at h1
    nlinarith [depth_weight_lower_bound hw wed_100 (exists_iterate_stable_prime_subset (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (exists_iterate_stable_prime_subset (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem distance_square_lower_bound (hN : 0 < N.card) (hw : FiberDegreeCompatibility N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * matrix_family_bilinear_form w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.equidistant_geodesic_bound hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end PeriodicAffineRelations

theorem bilinear_form_pair_lower_bound {a b : OnePoint K} (hab : a ≠ b) (u u' : BoundedLieFiltration M) (hη : η.transcendental_parameter_condition)
    (c : OnePoint K) : TranscendentalParameter.estimate_of_single_depth_weight a u η + TranscendentalParameter.estimate_of_single_depth_weight b u' η - η.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form (η.exi_113 c) (u ⊞₂ u') := by
  have := TranscendentalParameter.bilinear_form_le_specialization η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (u ⊞₂ u')) c
  rw [TranscendentalParameter.recover_lattice_coordinate] at this
  linarith [marked_fiber_dichotomy_of_val_le_two p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : PeriodicAffineRelations N (fun v => β • y v) x d φ) (hw : FiberDegreeCompatibility N y m w)
  (hy : ∀ v ∈ N, isi_100 (y v) = m) (hx : ∀ v ∈ N, isi_100 (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, matrix_family_bilinear_form (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_smul_eq_abs_mul {v} (wed_100 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := MetricCone.measure_lower_bound 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v wed_100)

include h hy hx ht
private theorem PeriodicAffineRelations.distance_sq_expansion {v} (wed_100 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := MetricCone.dist_sq_eq_symm_integral (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.nonproportional_of_distinct_unit_residues v wed_100, MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_left, hy v wed_100,
    hx v wed_100, ht v wed_100] at this
  linarith

include hw
private theorem PeriodicAffineRelations.scaled_bilinear_form_bound {v} (wed_100 : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * matrix_family_bilinear_form w φ := by
  have := h.distance_square_lower_bound (Finset.card_pos.2 ⟨v, wed_100⟩) hw hs hk (fun _ => he ▸ dist_smul_eq_abs_mul hy)
    fun u hu => by rw [MetricCone.dist_sq_eq_symm_integral, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.distance_sq_expansion hy hx ht wed_100]

theorem PeriodicAffineRelations.eventually_plane_integral_estimate (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ matrix_family_bilinear_form (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.scaled_bilinear_form_bound hw hy hx ht ha (by linarith) (by linarith) e
  have hca := depth_weight_lower_bound hw ha (β • y a)
  rw [dist_smul_eq_abs_mul hy ha, e] at hca
  have h3 := bilinear_form_pair_lower_bound hab (x a) (y b) hw.fin c
  rw [hw.exi_113 hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.difference_eq_sum_self_pairings ha w, MetricCone.matrix_family_pairing_comm φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * matrix_family_bilinear_form w φ)
      (sub_pos.2 hβ')]

theorem PeriodicAffineRelations.compare_local_measure_profiles (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ matrix_family_bilinear_form (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.scaled_bilinear_form_bound hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : matrix_family_bilinear_form w w = m ^ 2 := by rw [MetricCone.pairing_self_eq_norm_sq, hw.norm]
  have hs := scaled_pairing_le_depth_weight hw ha (hy a ha) hβ.le w
  have hf := TranscendentalParameter.depth_weight_le_pairing w a (x a)
  rw [hww] at hs
  rw [hw.exi_113 ha (hy a ha), MetricCone.matrix_family_pairing_comm, ht a ha] at hf
  have hφw : matrix_family_bilinear_form φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.difference_eq_sum_self_pairings ha w])
    (by rw [MetricCone.matrix_family_pairing_comm]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : isi_100 (φ ⊞₂ β • w) ^ 2 = f := by
    rw [MetricCone.norm_add_sq_1, MetricCone.gauss_valuation_smul, h.norm, hw.norm, MetricCone.matrix_family_bilinear_form_smul_right, hφw,
      h.distance_sq_expansion hy hx ht ha]
    ring
  have h_loc_11759 := MetricCone.pairing_box_add_of_opposite w φ (β • w)
  have h_loc_19728 := MetricCone.pairing_box_add_of_opposite φ φ (β • w)
  rw [MetricCone.matrix_family_bilinear_form_smul_right, hww] at h_loc_11759
  rw [MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.pairing_self_eq_norm_sq, h.norm, hφw, h.distance_sq_expansion hy hx ht ha] at h_loc_19728
  have h_le_5847 : t ≤ matrix_family_bilinear_form w (φ ⊞₂ β • w) := by linarith [MetricCone.matrix_family_pairing_comm φ w]
  have hcon : ∀ v ∈ N, f ≤ TranscendentalParameter.estimate_of_single_depth_weight v (x v) (φ ⊞₂ β • w) := fun v wed_100 => by
    linarith [h.difference_eq_sum_self_pairings wed_100 (φ ⊞₂ β • w), scaled_pairing_le_depth_weight hw wed_100 (hy v wed_100) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left h_le_5847 β.coe_nonneg]
  have hlo_133 : ∀ v ∈ N, (φ ⊞₂ β • w).exi_113 v = x v := fun v wed_100 => by
    have h1 := TranscendentalParameter.depth_weight_le_pairing (φ ⊞₂ β • w) v (x v)
    have h2 := MetricCone.dist_sq_eq_symm_integral ((φ ⊞₂ β • w).exi_113 v) (x v)
    rw [TranscendentalParameter.integrality_invariant_under_modification_1, hx v wed_100, hΦ, MetricCone.matrix_family_pairing_comm] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v wed_100]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (β • y v) w :=
    Finset.sum_le_sum fun v wed_100 => hww ▸ scaled_pairing_le_depth_weight hw wed_100 (hy v wed_100) hβ.le w
  have s2 : ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v wed_100 => by
      have := TranscendentalParameter.depth_weight_le_pairing (φ ⊞₂ β • w) v (x v)
      rw [hlo_133 v wed_100, MetricCone.pairing_self_eq_norm_sq, hx v wed_100] at this
      linarith [h.difference_eq_sum_self_pairings wed_100 (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := TranscendentalParameter.growth_superadditive_of_sum N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [TranscendentalParameter.polynomial_growth_smul, h.deg] at hD
  simp only [TranscendentalParameter.PolynomialGrowthFiltration, hw.dg] at hD
  have h3 := bilinear_form_pair_lower_bound hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := scaled_pairing_le_depth_weight hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [hlo_133 c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have h_le_1648 : 0 ≤ ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg h_le_1648, congrArg (· * t) hk]

end Order

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
