module

public import P.ExistsFiniteFiberOffExceptionalSet_M79506

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → BoundedLieFiltration M} {d m : ℝ} {φ w η : scalar_extension_condition_1 p M}

theorem single_depth_weight_difference_bound {s : OnePoint K} {z z' : BoundedLieFiltration M} {ξ : scalar_extension_condition_1 p M}
    (h : dist z z' ^ 2 + isi_100 ξ ^ 2 ≤ 2 * (TranscendentalParameter.estimate_of_single_depth_weight s z' ξ - TranscendentalParameter.estimate_of_single_depth_weight s z ξ)) (η : scalar_extension_condition_1 p M) :
    matrix_family_bilinear_form ξ η ≤ TranscendentalParameter.estimate_of_single_depth_weight s z' η - TranscendentalParameter.estimate_of_single_depth_weight s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using TranscendentalParameter.single_depth_weight_difference_ge ξ η s z z'

theorem growth_filtration_nonpos (h₀ : isi_100 (linear_relation_space p N z₀) = 0) (hη : η.transcendental_parameter_condition) : TranscendentalParameter.PolynomialGrowthFiltration N z₀ η ≤ 0 := by
  simpa [gauge_eq_zero_iff.1 h₀] using (transcendental_submodule_condition p N z₀).le η hη

theorem depth_weight_difference_bound (N : Finset (OnePoint K)) (x y : OnePoint K → BoundedLieFiltration M) (η : scalar_extension_condition_1 p M) :
    TranscendentalParameter.PolynomialGrowthFiltration N x η - TranscendentalParameter.PolynomialGrowthFiltration N y η = ∑ v ∈ N, (TranscendentalParameter.estimate_of_single_depth_weight v (x v) η - TranscendentalParameter.estimate_of_single_depth_weight v (y v) η) := by
  rw [Finset.sum_sub_distrib, TranscendentalParameter.PolynomialGrowthFiltration, TranscendentalParameter.PolynomialGrowthFiltration]
  ring

theorem depth_weight_lower_bound (hw : FiberDegreeCompatibility N y m w) {v} (wed_100 : v ∈ N) (z : BoundedLieFiltration M) :
    m ^ 2 - dist (y v) z * m ≤ TranscendentalParameter.estimate_of_single_depth_weight v z w := by
  have := TranscendentalParameter.weight_sub_le_dist_mul_sqrt w v (y v) z
  rw [hw.con v wed_100, hw.norm] at this
  linarith
theorem scaled_pairing_le_depth_weight (hw : FiberDegreeCompatibility N y m w) {v} (wed_100 : v ∈ N) (hn : isi_100 (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : scalar_extension_condition_1 p M) : θ * matrix_family_bilinear_form w η ≤ TranscendentalParameter.estimate_of_single_depth_weight v (θ • y v) η := by
  have h_loc_10794 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := measure_lower_bound 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← isi_100, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ depth_weight_lower_bound hw wed_100 (θ • y v)) θ.coe_nonneg
  have h₂ := single_depth_weight_difference_bound (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← isi_100, gauss_valuation_smul, gauss_valuation_smul, hn, hw.norm, TranscendentalParameter.estimate_zero, TranscendentalParameter.single_depth_weight_smul]
    nlinarith) η
  rwa [bilinear_form_smul_left, TranscendentalParameter.estimate_zero, sub_zero] at h₂

structure PeriodicAffineRelations (N : Finset (OnePoint K)) (z₀ x : OnePoint K → BoundedLieFiltration M) (d : ℝ) (φ : scalar_extension_condition_1 p M) : Prop where
  map_aeval_eq_aeval_map_of_compatible : isi_100 (linear_relation_space p N z₀) = 0
  nonproportional_of_distinct_unit_residues : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.transcendental_parameter_condition
  norm : isi_100 φ = d
  deg : TranscendentalParameter.PolynomialGrowthFiltration N z₀ φ = 0
  slope : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (x v) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ = d ^ 2

theorem exists_small_top_component_ne_zero (hN : 0 < N.card) (h₀ : isi_100 (linear_relation_space p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : isi_100 (linear_relation_space p N x) = N.card * d) : ∃ φ : scalar_extension_condition_1 p M, PeriodicAffineRelations N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := transcendental_submodule_condition p N x
  set φ := (N.card : ℝ≥0)⁻¹ • linear_relation_space p N x with hφ
  have fin : φ.transcendental_parameter_condition := H.fin.smul _
  have norm : isi_100 φ = d := by
    rw [hφ, gauss_valuation_smul, hS]
    push_cast
    field_simp
  have top : TranscendentalParameter.PolynomialGrowthFiltration N x φ = N.card * d ^ 2 := by
    rw [hφ, TranscendentalParameter.polynomial_growth_smul, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (x v) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ ≤ d ^ 2 := fun v wed_100 => by
    simpa only [dist_comm (x v), hd v wed_100, norm, ← pow_two] using TranscendentalParameter.weight_sub_le_dist_mul_sqrt φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := growth_filtration_nonpos h₀ fin
  have diff := depth_weight_difference_bound N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace PeriodicAffineRelations
variable (h : PeriodicAffineRelations N z₀ x d φ)
include h

theorem difference_eq_sum_self_pairings {v} (wed_100 : v ∈ N) (η : scalar_extension_condition_1 p M) : matrix_family_bilinear_form φ η ≤ TranscendentalParameter.estimate_of_single_depth_weight v (x v) η - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) η :=
  single_depth_weight_difference_bound (by rw [h.nonproportional_of_distinct_unit_residues v wed_100, h.norm, h.slope v wed_100, two_mul]) η

theorem geodesic_relation_eq_smul {θ : ℝ≥0} (hθ : θ ≤ 1) : linear_relation_space p N (fun v => exists_iterate_stable_prime_subset (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := transcendental_submodule_condition p N fun v => exists_iterate_stable_prime_subset (z₀ v) (x v) θ
  have norm := H.dist_le_of_approx_minimizers (transcendental_submodule_condition p N z₀)
  rw [gauge_eq_zero_iff.1 h.map_aeval_eq_aeval_map_of_compatible, ← isi_100, Finset.sum_congr rfl (g := fun _ => θ * d) fun v wed_100 => by
    rw [dist_comm, dist_interpolate_1 _ _ mem, h.nonproportional_of_distinct_unit_residues v wed_100], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := depth_weight_difference_bound N (fun v => exists_iterate_stable_prime_subset (z₀ v) (x v) θ) z₀ φ
  have finite_step_measure := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => TranscendentalParameter.estimate_of_single_depth_weight v (exists_iterate_stable_prime_subset (z₀ v) (x v) θ) φ - TranscendentalParameter.estimate_of_single_depth_weight v (z₀ v) φ) fun v wed_100 => by
      have := TranscendentalParameter.depth_weight_measure_condition φ v (z₀ v) (x v) θ mem
      rw [← h.slope v wed_100]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at finite_step_measure
  refine (H.eq_of_le_of_coatom (h.fin.smul _) ?_).symm
  rw [TranscendentalParameter.polynomial_growth_smul, gauss_valuation_smul, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left finite_step_measure (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (matrix_norm_nonneg _) norm 2
  nlinarith

theorem equidistant_geodesic_bound (hN : 0 < N.card) (hw : FiberDegreeCompatibility N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * matrix_family_bilinear_form w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (transcendental_submodule_condition p N fun v => exists_iterate_stable_prime_subset (z₀ v) (x v) θ).le w hw.fin
  rw [h.geodesic_relation_eq_smul hθ, matrix_family_bilinear_form_smul_right, TranscendentalParameter.PolynomialGrowthFiltration, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * TranscendentalParameter.estimate_of_single_depth_weight v (exists_iterate_stable_prime_subset (z₀ v) (x v) θ) w) fun v wed_100 => by
      have h₁ := mul_le_mul_of_nonneg_left (depth_weight_lower_bound hw wed_100 (exists_iterate_stable_prime_subset (z₀ v) (x v) θ)) hα.le
      have h₂ := dist_sq_geodesic_le (z₀ v) (x v) (y v) mem
      rw [hy v wed_100, hr v wed_100, h.nonproportional_of_distinct_unit_residues v wed_100] at h₂
      nlinarith [sq_nonneg (dist (y v) (exists_iterate_stable_prime_subset (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem distance_square_lower_bound (hN : 0 < N.card) (hw : FiberDegreeCompatibility N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * matrix_family_bilinear_form w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * matrix_family_bilinear_form w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * matrix_family_bilinear_form w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.equidistant_geodesic_bound hN hw hα hk hy hr hθ.1 hθ.2
end PeriodicAffineRelations

theorem bilinear_form_pair_lower_bound {a b : OnePoint K} (hab : a ≠ b) (u u' : BoundedLieFiltration M) (hη : η.transcendental_parameter_condition) (c : OnePoint K) :
    TranscendentalParameter.estimate_of_single_depth_weight a u η + TranscendentalParameter.estimate_of_single_depth_weight b u' η - η.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form (η.exi_113 c) (u ⊞₂ u') := by
  simpa only [TranscendentalParameter.recover_lattice_coordinate] using (marked_fiber_dichotomy_of_val_le_two p hab u u' hη).trans (TranscendentalParameter.bilinear_form_le_specialization η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : PeriodicAffineRelations N (fun v => β • y v) x d φ) (hw : FiberDegreeCompatibility N y m w)
  (hy : ∀ v ∈ N, isi_100 (y v) = m) (hx : ∀ v ∈ N, isi_100 (x v) ^ 2 = f) (ht : ∀ v ∈ N, matrix_family_bilinear_form (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_smul_eq_abs_mul {v} (wed_100 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := measure_lower_bound 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← isi_100, hy v wed_100] at this
include h hy hx ht
private theorem PeriodicAffineRelations.distance_sq_expansion {v} (wed_100 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.nonproportional_of_distinct_unit_residues v wed_100, dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, hy v wed_100, hx v wed_100, ht v wed_100]
  ring
include hw
private theorem PeriodicAffineRelations.scaled_bilinear_form_bound {v} (wed_100 : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * matrix_family_bilinear_form w φ := by
  have h₁ := h.distance_square_lower_bound (Finset.card_pos.2 ⟨v, wed_100⟩) hw hα hk (fun v wed_100 => dist_smul_eq_abs_mul hy wed_100) (r := m ^ 2 + f - 2 * t)
    fun v wed_100 => by rw [dist_sq_eq_symm_integral, hy v wed_100, hx v wed_100, ht v wed_100]
  rw [sq_abs, h.distance_sq_expansion hy hx ht wed_100] at h₁
  linarith

theorem PeriodicAffineRelations.eventually_plane_integral_estimate (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ matrix_family_bilinear_form (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.scaled_bilinear_form_bound hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have valuation_bound_finset_prod : β * m ^ 2 - t ≤ matrix_family_bilinear_form w φ := le_of_mul_le_mul_left (by linarith) pos
  have exists_uniform_threshold := depth_weight_lower_bound hw ha (β • y a)
  rw [dist_smul_eq_abs_mul hy ha, abs] at exists_uniform_threshold
  have difference_eq_sum_self_pairings := h.difference_eq_sum_self_pairings ha w
  have two := bilinear_form_pair_lower_bound hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.exi_113 hc (hy c hc)] at two
  rw [matrix_family_pairing_comm] at difference_eq_sum_self_pairings
  linarith

theorem PeriodicAffineRelations.compare_local_measure_profiles (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ matrix_family_bilinear_form (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have exists_uniform_threshold : ∀ v ∈ N, β * m ^ 2 ≤ TranscendentalParameter.estimate_of_single_depth_weight v (β • y v) w := fun v wed_100 => by
    simpa only [pairing_self_eq_norm_sq, hw.norm] using scaled_pairing_le_depth_weight hw wed_100 (hy v wed_100) hβ.le w
  have prod : matrix_family_bilinear_form w φ = t - β * m ^ 2 := by
    have low := h.scaled_bilinear_form_bound hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.difference_eq_sum_self_pairings ha w
    have fib := TranscendentalParameter.depth_weight_le_pairing w a (x a)
    rw [hw.exi_113 ha (hy a ha), matrix_family_pairing_comm, ht a ha] at fib
    rw [matrix_family_pairing_comm] at up
    exact le_antisymm (by linarith [exists_uniform_threshold a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.distance_sq_expansion hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.transcendental_parameter_condition := h.fin.box (hw.fin.smul β)
  have norm : isi_100 Φ ^ 2 = f := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, prod, h.norm, hw.norm, sq]
    ring
  have h_le_3792 : t ≤ matrix_family_bilinear_form w Φ := by
    have := pairing_box_add_of_opposite w φ (β • w)
    rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, hw.norm] at this
    linarith
  have h_le_130 : f - β * t ≤ matrix_family_bilinear_form φ Φ := by
    have := pairing_box_add_of_opposite φ φ (β • w)
    rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, h.norm, matrix_family_pairing_comm φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * matrix_family_bilinear_form (x v) (Φ.exi_113 v) = 2 * f - dist (x v) (Φ.exi_113 v) ^ 2 := fun v wed_100 => by
    rw [dist_sq_eq_symm_integral, TranscendentalParameter.integrality_invariant_under_modification_1, norm, hx v wed_100]
    ring
  have low : ∀ v ∈ N, f ≤ TranscendentalParameter.estimate_of_single_depth_weight v (x v) Φ := fun v wed_100 => by
    linarith [h.difference_eq_sum_self_pairings wed_100 Φ, scaled_pairing_le_depth_weight hw wed_100 (hy v wed_100) hβ.le Φ, mul_le_mul_of_nonneg_left h_le_3792 β.coe_nonneg]
  have fib : Φ.exi_113 c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, TranscendentalParameter.depth_weight_le_pairing Φ c (x c)]
  have dg : Φ.coefficient_bound_of_algebraic_independence ≤ 2 * t := by
    have h₁ := TranscendentalParameter.growth_superadditive_of_sum N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum exists_uniform_threshold
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => TranscendentalParameter.estimate_of_single_depth_weight v (β • y v) Φ) (g := fun _ => β * t) fun v wed_100 => by
      linarith [h.difference_eq_sum_self_pairings wed_100 Φ, le v wed_100, TranscendentalParameter.depth_weight_le_pairing Φ v (x v), sq_nonneg (dist (x v) (Φ.exi_113 v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, TranscendentalParameter.polynomial_growth_smul, TranscendentalParameter.PolynomialGrowthFiltration, TranscendentalParameter.PolynomialGrowthFiltration, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := scaled_pairing_le_depth_weight hw ha (hy a ha) le_rfl Φ
  have two := bilinear_form_pair_lower_bound hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
