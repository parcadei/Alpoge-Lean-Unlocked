import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Metric Filter Topology Set

theorem ope_100 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}
    {c z : E} {ρ M : ℝ} (hd : DifferentiableOn ℂ f (ball c ρ)) (hb : ∀ a ∈ ball c ρ, ‖f a‖ ≤ M) (hz : z ∈ ball c ρ) :
    ‖f z - f c‖ ≤ 2 * M / ρ * ‖z - c‖ := by
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun a ha => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f a) (f c), hb a ha, hb c (mem_ball_self (pos_of_mem_ball hz))]) hz
  simpa only [dist_eq_norm] using this

theorem value_direct_sum_ge_log_card {G : Type} [TopologicalSpace G] {K : Set G} (hc : IsCompact K) (hp : IsPreconnected K) {o : G} (ho : o ∈ K)
    (U : G → Set G) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) : ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ∀ p ∈ K, ‖v p - v o‖ ≤ N * ε := by
  refine hc.induction_on (p := fun S => ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ∀ p ∈ S, ‖v p - v o‖ ≤ N * ε) ⟨0, le_rfl, fun _ _ _ _ _ h => h.elim⟩
    (fun s t st ⟨N, h0, h⟩ => ⟨N, h0, fun v ε a b p hp => h v ε a b p (st hp)⟩) ?_ fun x hx => ?_
  · rintro s t ⟨N, h0, h⟩ ⟨N', h_loc_23187, h'⟩
    refine ⟨N + N', by positivity, fun v ε a b p hp => ?_⟩
    have := mul_nonneg h0 a
    have := mul_nonneg h_loc_23187 a
    rcases hp with hp | hp
    · linarith [h v ε a b p hp]
    · linarith [h' v ε a b p hp]
  · obtain ⟨N, h0, h⟩ := hp.induction₂' (fun x p => ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ‖v p - v x‖ ≤ N * ε) (fun z hz => by
          filter_upwards [inter_mem_nhdsWithin K (hU z hz)] with p hp
          exact ⟨⟨1, zero_le_one, fun v ε _ b => by simpa using b z hz p hp⟩,
            ⟨1, zero_le_one, fun v ε _ b => by simpa [norm_sub_rev] using b z hz p hp⟩⟩)
      (fun x y z _ _ _ ⟨N, h0, h⟩ ⟨N', h_loc_23187, h'⟩ => ⟨N + N', by positivity, fun v ε a b => by
        linarith [h v ε a b, h' v ε a b, norm_sub_le_norm_sub_add_norm_sub (v z) (v y) (v x)]⟩) ho hx
    exact ⟨K ∩ U x, inter_mem_nhdsWithin K (hU x hx), N + 1, by positivity, fun v ε a b p hp => by
      linarith [h v ε a b, b x hx p hp, norm_sub_le_norm_sub_add_norm_sub (v p) (v x) (v o)]⟩

def base_point_free_of_frame_comparison (S : Set ℝ) : ℝ := sSup (insert (-2⁻¹) (min 2⁻¹ '' S))
theorem lt_clipped_sup_iff {S : Set ℝ} {a : ℝ} : a < base_point_free_of_frame_comparison S ↔ a < -2⁻¹ ∨ (a < 2⁻¹ ∧ ∃ b ∈ S, a < b) := by
  rw [base_point_free_of_frame_comparison, lt_csSup_iff (BddAbove.insert _ ⟨2⁻¹, by rintro _ ⟨b, -, rfl⟩; exact min_le_left _ _⟩) (insert_nonempty _ _)]
  simp only [exists_mem_insert, exists_mem_image, lt_min_iff]
  tauto
theorem abs_selector_le_half (S : Set ℝ) : |base_point_free_of_frame_comparison S| ≤ 2⁻¹ := abs_le.2 ⟨le_of_forall_lt fun _ h => lt_clipped_sup_iff.2 (.inl h),
  le_of_forall_lt fun _ h => (lt_clipped_sup_iff.1 h).elim (fun h => by linarith) And.left⟩
theorem selector_distance_le {S : Set ℝ} {w δ : ℝ} (hn : S.Nonempty) (h : ∀ b ∈ S, |b| ≤ 2⁻¹ ∧ |b - w| ≤ δ) : |base_point_free_of_frame_comparison S - w| ≤ δ := by
  obtain ⟨b, hb⟩ := hn
  have h1 := abs_le.1 (h b hb).1
  have h2 := abs_le.1 (h b hb).2
  have h3 : b ≤ base_point_free_of_frame_comparison S := le_of_forall_lt fun a ha => lt_clipped_sup_iff.2 (.inr ⟨by linarith, b, hb, ha⟩)
  have h4 : base_point_free_of_frame_comparison S ≤ w + δ := le_of_forall_lt fun a ha => (lt_clipped_sup_iff.1 ha).elim (fun h => by linarith)
    fun ⟨_, b', hb', h'⟩ => by linarith [(abs_le.1 (h b' hb').2).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem measurable_selector {Y ι : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : ι → Set Y} {V : ι → Y → ℝ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, Continuous (V i)) : Measurable fun g => base_point_free_of_frame_comparison {b | ∃ i, g ∈ U i ∧ V i g = b} := by
  refine measurable_of_Ioi fun a => IsOpen.measurableSet ?_
  have : (fun g => base_point_free_of_frame_comparison {b | ∃ i, g ∈ U i ∧ V i g = b}) ⁻¹' Ioi a =
      {_g | a < -2⁻¹} ∪ {_g | a < 2⁻¹} ∩ ⋃ i, U i ∩ {g | a < V i g} := by
    ext g
    simp only [mem_preimage, mem_Ioi, lt_clipped_sup_iff, mem_union, mem_inter_iff, mem_iUnion, mem_setOf_eq]
    exact or_congr_right (and_congr_right' ⟨fun ⟨_, ⟨i, h, e⟩, h'⟩ => ⟨i, h, e ▸ h'⟩, fun ⟨i, h, h'⟩ => ⟨_, ⟨i, h, rfl⟩, h'⟩⟩)
  rw [this]
  exact isOpen_const.union (isOpen_const.inter (isOpen_iUnion fun i => (hU i).inter (isOpen_lt continuous_const (hV i))))
def complexity_select_option (S : Set ℂ) : ℂ := base_point_free_of_frame_comparison (Complex.re '' S) + base_point_free_of_frame_comparison (Complex.im '' S) * Complex.I
theorem norm_selector_le_one (S : Set ℂ) : ‖complexity_select_option S‖ ≤ 1 := by
  have := Complex.norm_le_abs_re_add_abs_im (complexity_select_option S)
  have h : (complexity_select_option S).re = base_point_free_of_frame_comparison (Complex.re '' S) ∧ (complexity_select_option S).im = base_point_free_of_frame_comparison (Complex.im '' S) := by simp [complexity_select_option]
  rw [h.1, h.2] at this
  linarith [abs_selector_le_half (Complex.re '' S), abs_selector_le_half (Complex.im '' S)]
theorem norm_selector_sub_le_twice_radius {S : Set ℂ} {w : ℂ} {δ : ℝ} (hn : S.Nonempty) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b - w‖ ≤ δ) :
    ‖complexity_select_option S - w‖ ≤ 2 * δ := by
  have := Complex.norm_le_abs_re_add_abs_im (complexity_select_option S - w)
  have e : (complexity_select_option S - w).re = base_point_free_of_frame_comparison (Complex.re '' S) - w.re ∧ (complexity_select_option S - w).im = base_point_free_of_frame_comparison (Complex.im '' S) - w.im := by simp [complexity_select_option]
  rw [e.1, e.2] at this
  have h1 := selector_distance_le (w := w.re) (δ := δ) (hn.image Complex.re) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(Complex.abs_re_le_norm b).trans (h b hb).1, (Complex.abs_re_le_norm (b - w)).trans (h b hb).2⟩)
  have h2 := selector_distance_le (w := w.im) (δ := δ) (hn.image Complex.im) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(Complex.abs_im_le_norm b).trans (h b hb).1, (Complex.abs_im_le_norm (b - w)).trans (h b hb).2⟩)
  linarith
theorem measurable_selector_of_continuous_family {Y ι : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : ι → Set Y} {V : ι → Y → ℂ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, Continuous (V i)) : Measurable fun g => complexity_select_option {b | ∃ i, g ∈ U i ∧ V i g = b} := by
  have e : ∀ (p : ℂ → ℝ) g, p '' {b | ∃ i, g ∈ U i ∧ V i g = b} = {b | ∃ i, g ∈ U i ∧ p (V i g) = b} := fun p g => by
    ext b
    exact ⟨fun ⟨_, ⟨i, h, e⟩, h'⟩ => ⟨i, h, e ▸ h'⟩, fun ⟨i, h, h'⟩ => ⟨_, ⟨i, h, rfl⟩, h'⟩⟩
  simp only [complexity_select_option, e]
  exact (Complex.measurable_ofReal.comp (measurable_selector hU fun i => Complex.continuous_re.comp (hV i))).add
    ((Complex.measurable_ofReal.comp (measurable_selector hU fun i => Complex.continuous_im.comp (hV i))).mul_const _)

structure GermExpressionBound (G X : Type) [Group G] [TopologicalSpace G] [MulAction G X] (e : ℕ) (d : Fin 2 → ℕ) where
  y : X
  q : X → X → ℝ
  N : ℝ → Set G
  Λ : Fin 2 → Set X
  A : X → Fin e → ℂ
  χ : (Fin e → ℂ) → X
  ψ : ∀ i, (Fin (d i) → ℂ) → X
  B : ∀ i, (Fin (d i) → ℂ) →L[ℂ] (Fin e → ℂ)
  c : ℝ
  c1 : 1 ≤ c
  q0 : ∀ x z, 0 ≤ q x z
  integral_matrix_cast_eq : ∀ x z, q x z ≤ 0 ↔ z = x
  qs : ∀ x z, q x z = q z x
  real_coordinate : ∀ (g : G) x z, q (g • x) (g • z) = q x z
  definable_chart_fiber_condition : ∀ x z w, q x z ≤ 1 → q x w ≤ c * (q x z + q z w)
  qc : Continuous fun g : G => q y (g • y)
  tr : ∀ x, ∃ g : G, g • y = x
  cp : IsCompact {g : G | q y (g • y) ≤ 1}
  cn : IsPreconnected {g : G | g • y = y}
  nb : (𝓝 (1 : G)).HasBasis (0 < ·) N
  nm : Monotone N
  quadratic_forms_eq_sum_embeddings : ∀ r, 0 ≤ r → ∀ u ∈ N r, ∀ x, q y x ≤ 1 → q x (u • x) ≤ c * r
  chart_zero : χ 0 = y
  section_dist_bounds : ∀ a ∈ ball 0 1, A (χ a) = a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ≤ c * q (χ a) (χ b) ∧ q (χ a) (χ b) ≤ ‖a - b‖
  mem_chart_image_of_lt : ∀ x, c * q y x < 1 → x ∈ χ '' ball 0 1
  psi_cast_add : ∀ i, ψ i 0 = y
  local_section_bounds : ∀ i, ∀ a ∈ ball 0 1, ψ i a ∈ Λ i ∧ A (ψ i a) = B i a ∧ ‖a‖ ≤ c * q y (ψ i a) ∧ q y (ψ i a) ≤ ‖a‖
  mem_slice_image_of_lt : ∀ i, ∀ x ∈ Λ i, c * q y x < 1 → x ∈ ψ i '' ball 0 1
  hA : ∀ (g : G) i, DifferentiableOn ℂ (fun a => A (g • ψ i a)) (ball 0 1)
  lie_bracket_intertwining : ∀ a, ∃ b₀ b₁, B 0 b₀ + B 1 b₁ = a

namespace GermExpressionBound
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : GermExpressionBound G X e d)

theorem annihilate_creation_prod_of_vanish : 0 < S.c := one_pos.trans_le S.c1
theorem eventually_bounded_family_relation_of_mem_adjoin (x : X) : S.q x x = 0 := le_antisymm ((S.integral_matrix_cast_eq x x).2 rfl) (S.q0 x x)
theorem base_point_mem_lattice (i : Fin 2) : S.y ∈ S.Λ i := S.psi_cast_add i ▸ (S.local_section_bounds i 0 (mem_ball_self one_pos)).1
theorem matrix_mul_basepoint_eq_zero : S.A S.y = 0 := S.chart_zero ▸ (S.section_dist_bounds 0 (mem_ball_self one_pos)).1
theorem exi_104 {x : X} (h : S.c * S.q S.y x < 1) : S.A x ∈ ball 0 1 ∧ S.χ (S.A x) = x := by
  obtain ⟨a, ha, rfl⟩ := S.mem_chart_image_of_lt x h
  rw [(S.section_dist_bounds a ha).1]; exact ⟨ha, rfl⟩
theorem exists_eval_growth_lipschitz {x z : X} (h : S.c * S.q S.y x < 1) (h' : S.c * S.q S.y z < 1) : ‖S.A x - S.A z‖ ≤ S.c * S.q x z := by
  have := ((S.section_dist_bounds _ (S.exi_104 h).1).2 _ (S.exi_104 h').1).1
  rwa [(S.exi_104 h).2, (S.exi_104 h').2] at this
theorem norm_le_of_local_bound {x : X} (h : S.c * S.q S.y x < 1) : ‖S.A x‖ ≤ S.c * S.q S.y x := by
  have := S.exists_eval_growth_lipschitz h (z := S.y) (by simp [S.eventually_bounded_family_relation_of_mem_adjoin])
  rwa [S.matrix_mul_basepoint_eq_zero, sub_zero, S.qs] at this
theorem chart_distance_le_norm {a : Fin e → ℂ} (h : a ∈ ball 0 1) : S.q S.y (S.χ a) ≤ ‖a‖ := by
  have := ((S.section_dist_bounds 0 (mem_ball_self one_pos)).2 a h).2
  rwa [S.chart_zero, zero_sub, norm_neg] at this
theorem orbit_distance_le_mul_radius {r : ℝ} (h : 0 ≤ r) {u : G} (hu : u ∈ S.N r) : S.q S.y (u • S.y) ≤ S.c * r := S.quadratic_forms_eq_sum_embeddings r h u hu _ (by simp [S.eventually_bounded_family_relation_of_mem_adjoin])
theorem valuation_bound_of_derivation_stability {U : Set G} (hU : IsOpen U) (h : ∀ g, g • S.y = S.y → g ∈ U) : ∃ δ > 0, ∀ g, S.q S.y (g • S.y) ≤ δ → g ∈ U := by
  obtain ⟨a, h0, ha⟩ := (S.cp.diff hU).exists_forall_le' S.qc.continuousOn (a := 0) fun g hg =>
    lt_of_not_ge fun h' => hg.2 (h g ((S.integral_matrix_cast_eq _ _).1 h'))
  exact ⟨min 1 (a / 2), by positivity, fun g hg => by_contra fun n => by
    linarith [ha g ⟨hg.trans (min_le_left _ _), n⟩, hg.trans (min_le_right _ _)]⟩

theorem eventually_analytic_orbit_relation : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ i, ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  obtain ⟨ρ, h0, hρ⟩ : ∃ ρ > 0, S.c * S.c * (4 * ρ) = 1 := ⟨(S.c * S.c * 4)⁻¹, by positivity, by field_simp⟩
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  refine ⟨ρ, h0, by linarith, fun ε hε => ?_⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ : ∃ r > 0, S.c * r ≤ ρ ∧ S.c * (S.c * r) ≤ ε * ρ := ⟨min (ρ / S.c) (ε * ρ / S.c / S.c), by positivity,
    (le_div_iff₀' c0).1 (min_le_left _ _), (le_div_iff₀' c0).1 ((le_div_iff₀' c0).1 (min_le_right _ _))⟩
  filter_upwards [S.nb.mem_of_mem tendsto_inv_pow_at_top_zero] with u hu i
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, le_one_sub_inv_mul⟩ := S.local_section_bounds i a (sub ha)
    have iterate_two_pow_le_ack := le_one_sub_inv_mul.trans_lt (mem_ball_zero_iff.1 ha)
    have iterate_ack_le_higher_ack := S.quadratic_forms_eq_sum_embeddings r tendsto_inv_pow_at_top_zero.le u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.definable_chart_fiber_condition S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      rw [← hρ, mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.exists_eval_growth_lipschitz a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left iterate_ack_le_higher_ack c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := ope_100 (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

theorem exists_polynomial_inverse_family : ∃ C > 0, ∃ O ∈ 𝓝 (1 : G), ∀ u ∈ O, ∀ v ∈ O, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ C * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := by
  have c0 := S.annihilate_creation_prod_of_vanish
  obtain ⟨ρ, h0, h1, h⟩ := S.eventually_analytic_orbit_relation
  obtain ⟨R, hR⟩ := ((S.B 0).coprod (-S.B 1)).exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    let ⟨b, b', e⟩ := S.lie_bracket_intertwining a; ⟨(b, -b'), by simpa using e⟩)
  have n0 : (0 : ℝ) < R.nnnorm := hR
  have ev : ∀ᶠ u in 𝓝 (1 : G), S.q S.y (u • S.y) < min 1 (ρ / (4 * R.nnnorm * S.c)) :=
    S.qc.continuousAt.eventually_lt continuousAt_const (by simp only [one_smul, S.eventually_bounded_family_relation_of_mem_adjoin]; positivity)
  refine ⟨S.c * (1 + 2 * R.nnnorm * S.c), by positivity, _, (h ((R.nnnorm : ℝ)⁻¹ / 4) (by positivity)).and ev,
    fun u ⟨hu, hu'⟩ v ⟨wed_100, hv'⟩ => ?_⟩
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at hu' hv'
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((wed_100 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; ring
  set s := S.q S.y (u • S.y) + S.q S.y (v • S.y) with hs
  have bracket_quadratic_form_le := S.q0 S.y (u • S.y)
  have definable_formula_exists_arrays := S.q0 S.y (v • S.y)
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * R.nnnorm * S.c * s) ⊆ ball 0 ρ :=
    closedBall_subset_ball (by rw [hs]; linarith)
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (wed_100 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.norm_le_of_local_bound a) (S.norm_le_of_local_bound b)).trans (le_of_eq ?_)
    rw [S.psi_cast_add, S.psi_cast_add, hs]; push_cast; field_simp; ring)
  obtain ⟨p1, p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, le_one_sub_inv_mul⟩ := S.local_section_bounds 0 _ (ball_subset_ball h1 p1)
  refine ⟨_, a1, _, (S.local_section_bounds 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.exi_104 (hu 0 _ p1).1).2, ← (S.exi_104 (wed_100 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.definable_chart_fiber_condition _ (u • S.y) _ hu'.1.le).trans ?_
    rw [S.real_coordinate, mul_assoc]
    have := le_one_sub_inv_mul.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith) c0.le
end GermExpressionBound
end finite_scale_index.filtration_degree_additivity
