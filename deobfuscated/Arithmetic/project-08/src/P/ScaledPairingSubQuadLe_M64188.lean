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
  rw [smooth_transition_chain_rule, MetricConeWithPairing.matrix_family_pairing_comm]
  exact sub_nonneg.2 (W.pairing_le_busemann 𝔭 z x h_prime_4)
theorem transition_smul_invariant {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (g : ProjectiveVarieties_1) (z x : W.X) : W.smooth_transition_chain_rule 𝔭 (g • z) (g • x) = W.smooth_transition_chain_rule 𝔭 z x := by
  rw [smooth_transition_chain_rule, smooth_transition_chain_rule, W.map_smul_1 𝔭 g x h_prime_4, W.pairing_smul_invariant 𝔭 g z _ h_prime_4, W.bilinear_form_smul_invariant_1]
private theorem modular_matrix_entry_zero {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (p) : W.modular_matrix_entry 𝔭 0 p = 0 := by
  rw [← MetricConeWithPairing.zero_smul' (0 : W.X), W.bound_smul 𝔭 0 0 p h_prime_4, NNReal.coe_zero, zero_mul]
theorem two_point_difference_le_dist_product {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x : W.X) (p q) : W.modular_matrix_entry 𝔭 x p - W.modular_matrix_entry 𝔭 x q ≤ isi_100 x * dist p q := by
  simpa only [W.modular_matrix_entry_zero h_prime_4, sub_zero] using W.abs_sub_le_mul_dist 𝔭 x 0 p q h_prime_4
theorem modular_entry_sub_le_dist_mul {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x y : W.X) (p) :
    W.modular_matrix_entry 𝔭 x p - W.modular_matrix_entry 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.busemann_basepoint_eq_zero 𝔭 _ h_prime_4, sub_zero] using W.abs_sub_le_mul_dist 𝔭 x y p (W.ν 𝔭 0) h_prime_4
theorem continuous_modular_matrix_entry {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) : Continuous fun q : W.X × W.B 𝔭 => W.modular_matrix_entry 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + isi_100 p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.modular_entry_sub_le_dist_mul h_prime_4 q.1 p.1 q.2
    have h₂ := W.modular_entry_sub_le_dist_mul h_prime_4 p.1 q.1 q.2
    have h₃ := W.two_point_difference_le_dist_product h_prime_4 p.1 q.2 p.2
    have h₄ := W.two_point_difference_le_dist_product h_prime_4 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + isi_100 p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem local_product_le_global_product {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x z : W.X) : W.modular_matrix_entry 𝔭 x (W.ν 𝔭 z) ≤ isi_100 x * isi_100 z := by
  simpa only [W.busemann_basepoint_eq_zero 𝔭 x h_prime_4, sub_zero, W.dist_origin 𝔭 z h_prime_4] using W.two_point_difference_le_dist_product h_prime_4 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem pairing_radial_map_smul {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (t : ℝ≥0) (x : W.X) : W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (t • x)) = t * isi_100 x ^ 2 := by
  refine le_antisymm ((W.local_product_le_global_product h_prime_4 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.pairing_le_busemann 𝔭 x _ h_prime_4))
  · rw [MetricConeWithPairing.gauss_valuation_smul]
    ring
  · rw [MetricConeWithPairing.bilinear_form_smul_right, MetricConeWithPairing.norm_sq_eq_step_sum]
theorem valuation_eq_of_entry_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {x z : W.X} (hn : isi_100 x = isi_100 z)
    (h : isi_100 z ^ 2 ≤ W.modular_matrix_entry 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.dist_sq_le 𝔭 x (W.ν 𝔭 z) h_prime_4
  rw [W.dist_origin 𝔭 z h_prime_4, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem scaled_pairing_sub_quad_le {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.smooth_transition_chain_rule 𝔭 z (t • x) - ς ^ 2 * (t * isi_100 z ^ 2 / 2) ≤ W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (t • x)) +
      W.modular_matrix_entry 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.modular_matrix_entry 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.local_product_le_global_product h_prime_4 (x ⊞ ς • z) (t • x)
  have box : isi_100 (x ⊞ ς • z) ^ 2 = isi_100 x ^ 2 + ς ^ 2 * isi_100 z ^ 2 + 2 * (ς * matrix_family_bilinear_form x z) := by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, ← MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.gauss_valuation_smul, MetricConeWithPairing.bilinear_form_smul_right,
      mul_pow]
  have mean : isi_100 (x ⊞ ς • z) * isi_100 x ≤ isi_100 x ^ 2 + ς * matrix_family_bilinear_form x z + ς ^ 2 * isi_100 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (isi_100 (x ⊞ ς • z) - isi_100 x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricConeWithPairing.gauss_valuation_smul] at upper
  rw [W.pairing_radial_map_smul h_prime_4, W.bound_smul 𝔭 ς z _ h_prime_4, smooth_transition_chain_rule, MetricConeWithPairing.bilinear_form_smul_invariant]
  linarith
theorem directional_defect_bound {ι : Type} [Fintype ι] (𝔭 : ι → PadicComplexValuation) (h_prime_4 : ∀ a, (𝔭 a).AffineRelationSystem R)
    (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.smooth_transition_chain_rule (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * isi_100 z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς h_arg_11528 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h_prime_4 hd
  have theta_addition_condition_of_plane_curve := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.scaled_pairing_sub_quad_le (h_prime_4 a) x z (t a) ς) (depth_nonneg (h_prime_4 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.smooth_transition_chain_rule (𝔭 a) z (t a • x) - ς ^ 2 * (t a * isi_100 z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.smooth_transition_chain_rule (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at theta_addition_condition_of_plane_curve
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at theta_addition_condition_of_plane_curve
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem local_action_preserves_distance {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {S : Set W.X} (h : W.matrix_family_prime_weight_condition 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.abs_sub_le_mul_dist 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h_prime_4
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have h_loc_7969 := h y hy y hy
  unfold smooth_transition_chain_rule at hxx hxy hyx h_loc_7969
  have hd := MetricConeWithPairing.frame_dist_sq_eq_integral x y
  have hc := MetricConeWithPairing.matrix_family_pairing_comm x y
  refine le_antisymm (W.dist_map_le_1 𝔭 x y h_prime_4) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem valuation_map_midpoint {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {S : Set W.X} (h : W.matrix_family_prime_weight_condition 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = Had_100.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := MetricConeWithPairing.common_zero_iff_of_span_eq x x y
  have right := MetricConeWithPairing.common_zero_iff_of_span_eq y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine Had_100.eq_segment_point_of_dist_le (by norm_num) ?_ ?_
  · rw [W.local_action_preserves_distance h_prime_4 h hx hm, W.local_action_preserves_distance h_prime_4 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.local_action_preserves_distance h_prime_4 h hm hy, W.local_action_preserves_distance h_prime_4 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem prime_weight_of_degree_additive {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.matrix_family_prime_weight_condition 𝔭 S := by
  intro x hx z hz
  have bound := W.directional_defect_bound (fun _ : Unit => 𝔭) (fun _ => h_prime_4) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.transition_nonneg h_prime_4 z x)
private theorem local_value_midpoint_bound {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {S : Set W.X} (h : W.matrix_family_prime_weight_condition 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : ConeGramRealization W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = Had_100.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.valuation_witness_smul, c.weierstrass_operator_add]
  rw [eq]
  exact W.valuation_map_midpoint h_prime_4 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem exists_bounded_orthogonal_family {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.matrix_family_prime_weight_condition 𝔭 S ∧ W.matrix_family_prime_weight_condition 𝔭 S' ∧
      (∀ l, isi_100 (y l) ≤ N) ∧ Pairwise (fun l l' => matrix_family_bilinear_form (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : ConeGramRealization W.X _ Γ) (c' : ConeGramRealization W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, ske_100, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have mab_100 := FiniteEnumeration_8.dist_comb_dyadic_sum_le c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using ske_100)
  have valuation_aeval_lt_one_iff_specialize := FiniteEnumeration_8.dist_comb_dyadic_sum_le c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using ske_100)
  have valuation_matrix_of_block_normal_form := FiniteEnumeration_8.midpoint_maps_comparison (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.local_value_midpoint_bound h_prime_4 hS c hc) (W.local_value_midpoint_bound h_prime_4 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.weierstrass_operator_add, c'.weierstrass_operator_add, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.dist_map_le_1 𝔭 _ _ h_prime_4).trans mab_100) valuation_matrix_of_block_normal_form) ?_)
  rw [dist_comm]
  exact (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans valuation_aeval_lt_one_iff_specialize
theorem bilinear_distance_estimate {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (x' x'' ω : W.X) (h : matrix_family_bilinear_form x' ω ≤ matrix_family_bilinear_form x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * isi_100 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.smooth_transition_chain_rule 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have valuation_aeval_lt_one_iff_specialize : dist p q' ≤ isi_100 ω + δ := by
    linarith [W.dist_map_le_1 𝔭 x' (x' ⊞ ω) h_prime_4, MetricConeWithPairing.dist_add_le_norm x' ω]
  have h_le_1625 : dist p q'' ≤ isi_100 ω + δ := by
    linarith [W.dist_map_le_1 𝔭 x'' (x'' ⊞ ω) h_prime_4, MetricConeWithPairing.dist_add_le_norm x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, matrix_family_bilinear_form x ω + isi_100 ω ^ 2 ≤ W.modular_matrix_entry 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.matrix_family_pairing_comm]
    exact (MetricConeWithPairing.pairing_box_superadditive ω x ω).trans (W.pairing_le_busemann 𝔭 ω _ h_prime_4)
  have h_le_4189 : matrix_family_bilinear_form x' ω + isi_100 ω ^ 2 ≤ W.modular_matrix_entry 𝔭 ω (Had_100.mid q' q'') := by
    refine le_trans ?_ (W.busemann_function_condition 𝔭 ω h_prime_4 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have nonproportional_of_distinct_unit_residues : isi_100 ω ^ 2 - dist p (Had_100.mid q' q'') ^ 2 ≤ 2 * W.smooth_transition_chain_rule 𝔭 ω x' := by
    have exists_eval_growth_lipschitz := W.two_point_difference_le_dist_product h_prime_4 ω (Had_100.mid q' q'') p
    rw [dist_comm _ p] at exists_eval_growth_lipschitz
    rw [smooth_transition_chain_rule, ← hp]
    nlinarith [sq_nonneg (isi_100 ω - dist p (Had_100.mid q' q''))]
  have cn := Had_100.dist_midpoint_sq_le q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg valuation_aeval_lt_one_iff_specialize 2
  have h_loc_8004 := pow_le_pow_left₀ dist_nonneg h_le_1625 2
  linarith

end EquivariantCone

end Ari_102.number_field_zeta_condition
