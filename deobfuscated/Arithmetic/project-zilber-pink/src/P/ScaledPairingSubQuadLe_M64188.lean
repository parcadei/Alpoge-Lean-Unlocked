module

public import P.PadicComplexValuation_M68977
import P.ExistsBoundedCounterexampleCondition_M60024
import P.MidpointPreservingMapEstimate_M69968

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)
private theorem depth_nonneg {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) : 0 ≤ 𝔭.depth R := h_prime_4.2.1.tendsto_log_ratio_and_nonneg.2
theorem transition_nonneg {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (z x : W.X) : 0 ≤ W.smooth_transition_chain_rule 𝔭 z x := by
  unfold smooth_transition_chain_rule
  linarith [W.pairing_le_busemann 𝔭 z x h_prime_4, MetricConeWithPairing.matrix_family_pairing_comm z x]
theorem transition_smul_invariant {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (g : ProjectiveVarieties_1) (z x : W.X) :
    W.smooth_transition_chain_rule 𝔭 (g • z) (g • x) = W.smooth_transition_chain_rule 𝔭 z x := by
  simp only [smooth_transition_chain_rule, W.map_smul_1 𝔭 g x h_prime_4, W.pairing_smul_invariant 𝔭 g z _ h_prime_4, W.bilinear_form_smul_invariant_1]
private theorem modular_matrix_entry_zero {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (p) : W.modular_matrix_entry 𝔭 0 p = 0 := by
  simpa [MetricConeWithPairing.zero_smul'] using W.bound_smul 𝔭 0 0 p h_prime_4
theorem two_point_difference_le_dist_product {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x : W.X) (p q) :
    W.modular_matrix_entry 𝔭 x p - W.modular_matrix_entry 𝔭 x q ≤ isi_100 x * dist p q := by
  have h := W.abs_sub_le_mul_dist 𝔭 x 0 p q h_prime_4
  rw [modular_matrix_entry_zero W h_prime_4, modular_matrix_entry_zero W h_prime_4] at h
  simpa using h
theorem modular_entry_sub_le_dist_mul {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x y : W.X) (p) :
    W.modular_matrix_entry 𝔭 x p - W.modular_matrix_entry 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.abs_sub_le_mul_dist 𝔭 x y p (W.ν 𝔭 0) h_prime_4
  rw [W.busemann_basepoint_eq_zero 𝔭 x h_prime_4, W.busemann_basepoint_eq_zero 𝔭 y h_prime_4] at h
  linarith
theorem continuous_modular_matrix_entry {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) :
    Continuous fun q : W.X × W.B 𝔭 => W.modular_matrix_entry 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + isi_100 q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := modular_entry_sub_le_dist_mul W h_prime_4 q₀.1 q.1 q.2
    have b := two_point_difference_le_dist_product W h_prime_4 q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [modular_entry_sub_le_dist_mul W h_prime_4 q.1 q₀.1 q.2, two_point_difference_le_dist_product W h_prime_4 q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + isi_100 q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem local_product_le_global_product {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x z : W.X) :
    W.modular_matrix_entry 𝔭 x (W.ν 𝔭 z) ≤ isi_100 x * isi_100 z := by
  have h := two_point_difference_le_dist_product W h_prime_4 x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.busemann_basepoint_eq_zero 𝔭 x h_prime_4, sub_zero, W.dist_origin 𝔭 z h_prime_4] at h
theorem pairing_radial_map_smul {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (t : ℝ≥0) (x : W.X) :
    W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (t • x)) = t * isi_100 x ^ 2 := by
  have up := local_product_le_global_product W h_prime_4 x (t • x)
  have lo := W.pairing_le_busemann 𝔭 x (t • x) h_prime_4
  rw [MetricConeWithPairing.gauss_valuation_smul] at up
  rw [MetricConeWithPairing.bilinear_form_smul_right, ← MetricConeWithPairing.norm_sq_eq_step_sum] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem valuation_eq_of_entry_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {x z : W.X} (hn : isi_100 x = isi_100 z)
    (h : isi_100 z ^ 2 ≤ W.modular_matrix_entry 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.dist_sq_le 𝔭 x (W.ν 𝔭 z) h_prime_4
  rw [W.dist_origin 𝔭 z h_prime_4, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem scaled_pairing_sub_quad_le {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.smooth_transition_chain_rule 𝔭 z (t • x) - ς ^ 2 * (t * isi_100 z ^ 2 / 2) ≤ W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (t • x)) +
      W.modular_matrix_entry 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.modular_matrix_entry 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : isi_100 (x ⊞ ς • z) ^ 2 = isi_100 x ^ 2 + (ς : ℝ) ^ 2 * isi_100 z ^ 2 + 2 * ς * matrix_family_bilinear_form x z := by
    simp only [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, MetricConeWithPairing.bilinear_form_smul_invariant, MetricConeWithPairing.bilinear_form_smul_right]
    ring
  have hb := local_product_le_global_product W h_prime_4 (x ⊞ ς • z) (t • x)
  rw [MetricConeWithPairing.gauss_valuation_smul] at hb
  rw [smooth_transition_chain_rule, MetricConeWithPairing.bilinear_form_smul_invariant, pairing_radial_map_smul W h_prime_4, W.bound_smul 𝔭 ς z _ h_prime_4]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (isi_100 (x ⊞ ς • z) - isi_100 x))]
theorem directional_defect_bound {ι : Type} [Fintype ι] (𝔭 : ι → PadicComplexValuation) (h_prime_4 : ∀ a, (𝔭 a).AffineRelationSystem R)
    (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.smooth_transition_chain_rule (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * isi_100 z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_arg_11528 hpos
  have h_lt_1150 : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_prime_4 hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (scaled_pairing_sub_quad_le W (h_prime_4 a) x z (t a) ς) (depth_nonneg (h_prime_4 a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ h_lt_1150
  nlinarith
theorem local_action_preserves_distance {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {S : Set W.X} (h : W.matrix_family_prime_weight_condition 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [matrix_family_prime_weight_condition, smooth_transition_chain_rule, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.abs_sub_le_mul_dist 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_prime_4, MetricConeWithPairing.frame_dist_sq_eq_integral x y, MetricConeWithPairing.matrix_family_pairing_comm x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.dist_map_le_1 𝔭 x y h_prime_4) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.dist_map_le_1 𝔭 x y h_prime_4]
theorem valuation_map_midpoint {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {S : Set W.X} (h : W.matrix_family_prime_weight_condition 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = Had_100.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := Had_100.dist_sq_geodesic_le (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [local_action_preserves_distance W h_prime_4 h hm hx, local_action_preserves_distance W h_prime_4 h hm hy,
    local_action_preserves_distance W h_prime_4 h hx hy] at g
  have c1 := MetricConeWithPairing.common_zero_iff_of_span_eq x x y
  have c2 := MetricConeWithPairing.common_zero_iff_of_span_eq y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (Had_100.exists_iterate_stable_prime_subset (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := Had_100.exists_iterate_stable_prime_subset (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem prime_weight_of_degree_additive {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.matrix_family_prime_weight_condition 𝔭 S := by
  intro x hx z hz
  have hs := directional_defect_bound W (fun _ : Unit => 𝔭) (fun _ => h_prime_4)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (transition_nonneg W h_prime_4 z x)
  nlinarith
private theorem local_value_midpoint_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {S : Set W.X} (h : W.matrix_family_prime_weight_condition 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : ConeGramRealization W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      Had_100.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.valuation_witness_smul, c.weierstrass_operator_add]
  rw [hm]
  exact valuation_map_midpoint W h_prime_4 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem exists_bounded_orthogonal_family {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.matrix_family_prime_weight_condition 𝔭 S ∧ W.matrix_family_prime_weight_condition 𝔭 S' ∧
      (∀ l, isi_100 (y l) ≤ N) ∧ Pairwise (fun l l' => matrix_family_bilinear_form (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : ConeGramRealization W.X _ Γ)
        (c' : ConeGramRealization W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, h_loc_2977, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, h_loc_8553⟩ :=
      h (2 ^ j)
    have h_loc_21451 := FiniteEnumeration_8.midpoint_maps_comparison (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (local_value_midpoint_bound W h_prime_4 hS c hc) (local_value_midpoint_bound W h_prime_4 hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.weierstrass_operator_add, c'.weierstrass_operator_add, hx, hx', (hy l).1, (hy l).2]
        exact h_loc_8553 l
    have box {Γ₀} (c₀ : ConeGramRealization W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      FiniteEnumeration_8.dist_comb_dyadic_sum_le c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l exists_compatible_local_transform => by beta_reduce; rw [e₀, e₀]; exact h_loc_2977 exists_compatible_local_transform
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at h_loc_21451 d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.dist_map_le_1 𝔭 _ _ h_prime_4).trans d1)
      h_loc_21451) ((dist_comm _ _).trans_le ((W.dist_map_le_1 𝔭 _ _ h_prime_4).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem bilinear_distance_estimate {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x' x'' ω : W.X) (h : matrix_family_bilinear_form x' ω ≤ matrix_family_bilinear_form x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * isi_100 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.smooth_transition_chain_rule 𝔭 ω x' := by
  have hb (y : W.X) : matrix_family_bilinear_form y ω + isi_100 ω ^ 2 ≤ W.modular_matrix_entry 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := MetricConeWithPairing.pairing_box_superadditive ω y ω
    rw [MetricConeWithPairing.matrix_family_pairing_comm ω y, ← MetricConeWithPairing.norm_sq_eq_step_sum] at this
    exact this.trans (W.pairing_le_busemann 𝔭 ω _ h_prime_4)
  have cc := W.busemann_function_condition 𝔭 ω h_prime_4 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := two_point_difference_le_dist_product W h_prime_4 ω (Had_100.exists_iterate_stable_prime_subset (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := Had_100.dist_sq_geodesic_le (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ isi_100 ω :=
    (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (MetricConeWithPairing.dist_add_le_norm x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + isi_100 ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (MetricConeWithPairing.dist_add_le_norm x'' ω)]
  set m := Had_100.exists_iterate_stable_prime_subset (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold smooth_transition_chain_rule
  linarith [hb x', hb x'', sq_nonneg (isi_100 ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end EquivariantCone

end Ari_102.number_field_zeta_condition
