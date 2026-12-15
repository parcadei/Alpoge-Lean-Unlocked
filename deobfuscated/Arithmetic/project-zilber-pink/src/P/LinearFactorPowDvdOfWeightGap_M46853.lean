import P.AnalyticAtOfLocalCondition_M92813

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.bounded_span_condition
open finite_scale_index.N.A Module

theorem exists_auxiliary_scale {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {E H F : A} (r1 : E * F = F * E + H)
    (r2 : H * E = E * H + 2 * E) (add_le_mul_add_div : H * F = F * H - 2 * F) (c : E * E * E = 0) :
    E * E * H = -(2 * (E * E)) ∧ E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 ∧ H * H * H * H * H = 5 * (H * H * H) - 4 * H := by
  have d : ∀ (n : ℕ) (x : A), n ≠ 0 → n • x = 0 → x = 0 := fun n x h e => by
    rw [← Nat.cast_smul_eq_nsmul K] at e
    exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h)
  have a : E * E * F = F * E * E + 2 * (E * H) + 2 * E := by
    linear_combination (norm := noncomm_ring) E * r1 + r1 * E + r2
  have a1 : E * E * H + 2 * (E * E) = 0 := d 3 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) c * F - F * c - E * a - r1 * E * E - r2 * E - E * r2)
  have a2 : E * H * H + E * H - F * E * E = 0 := d 2 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) a1 * F - E * E * add_le_mul_add_div - a * H - F * a1)
  have a3 : H * H * H - 3 * (H * H) + 2 * H + F * E * H * H - 5 * (F * E * H) - F * F * E * E = 0 := by
    linear_combination (norm := noncomm_ring) a2 * F + F * a - E * H * add_le_mul_add_div - E * add_le_mul_add_div * H + E * add_le_mul_add_div - r1 * (H * H - 3 * H + 2)
  have le_one_sub_inv_mul : E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 := by
    linear_combination (norm := noncomm_ring) a2 * (H + 2) + F * a1
  exact ⟨eq_neg_of_add_eq_zero_left a1, le_one_sub_inv_mul, by
    linear_combination (norm := noncomm_ring) a3 * (H * H + 3 * H + 2) - F * le_one_sub_inv_mul * (H - 5) + F * F * a1 * (H + 1)⟩

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {e h f y u v w : G} {l : ℝ}
structure AdjointGeneratingTriple (e h f : G) : Prop where
  c : ∀ u : G, ⁅e, ⁅e, ⁅e, u⁆⁆⁆ = 0
  lie_generators_eq_smul : ⁅e, f⁆ = h
  he : ⁅h, e⁆ = (2 : ℝ) • e
  hf : ⁅h, f⁆ = (-2 : ℝ) • f

namespace AdjointGeneratingTriple
variable (T : AdjointGeneratingTriple e h f)
include T
theorem continuous_matrix_intertwining (u : G) : ⁅e, ⁅e, ⁅h, u⁆⁆⁆ = (-2 : ℝ) • ⁅e, ⁅e, u⁆⁆ ∧
    ⁅h, ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆⁆ = (5 : ℝ) • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ - (4 : ℝ) • ⁅h, u⁆ := by
  obtain ⟨a, -, b⟩ := exists_auxiliary_scale (K := ℝ) (E := ad e) (H := ad h) (F := ad f)
    (LinearMap.ext fun x => by simp [← T.lie_generators_eq_smul]) (LinearMap.ext fun x => by
      have := leibniz_lie h e x
      simp [this, T.he, two_smul, two_mul, add_comm]) (LinearMap.ext fun x => by
      have := leibniz_lie h f x
      simp [this, T.hf, two_smul, two_mul, sub_eq_neg_add]) (LinearMap.ext T.c)
  have a := LinearMap.congr_fun a u
  have b := LinearMap.congr_fun b u
  simp only [End.mul_apply, LieAlgebra.ad_apply, LinearMap.neg_apply, LinearMap.sub_apply, End.ofNat_apply] at a b
  exact ⟨by rw [a]; module, by rw [b]; module⟩
theorem up (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅e, u⁆⁆ = (2 + l) • ⁅e, u⁆ := lie_eigenvalue_add T.he a
theorem exi_145 (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅f, u⁆⁆ = (-2 + l) • ⁅f, u⁆ := lie_eigenvalue_add T.hf a
theorem wei_121 (a : ⁅h, u⁆ = l • u) (n : 2 < |l|) : u = 0 := by
  have b := (T.continuous_matrix_intertwining u).2
  simp only [a, lie_smul, smul_smul, ← sub_smul] at b
  have k : 4 < l * l := by rw [← abs_mul_abs_self]; nlinarith
  refine (smul_eq_zero.1 (show (l * ((l * l - 1) * (l * l - 4))) • u = 0 by rw [← sub_eq_zero.2 b]; module)).resolve_left
    (mul_ne_zero (fun z => by rw [z] at k; linarith) (mul_pos (by linarith) (by linarith)).ne')
theorem exi_138 {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : 2 < l + k) : ⁅u, v⁆ = 0 :=
  T.wei_121 (lie_eigenvalue_add a b) (n.trans_le (le_abs_self _))
theorem raising_lowering_eq_weight_smul (a : ⁅h, u⁆ = l • u) (n : 0 < l) : ⁅e, ⁅f, u⁆⁆ = l • u := by
  rw [leibniz_lie, T.lie_generators_eq_smul, a, T.exi_138 T.he a (by linarith), lie_zero, add_zero]
theorem exists_approx_of_decomposition_invariant (u : G) : ∃ a b c d g : G, u = a + b + c + d + g ∧ ⁅h, a⁆ = (-2 : ℝ) • a ∧ ⁅h, b⁆ = (-1 : ℝ) • b ∧
    ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g := by
  let s := fun a b c d g : ℝ => a • u + b • ⁅h, u⁆ + c • ⁅h, ⁅h, u⁆⁆ + d • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ + g • ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆
  refine ⟨s 0 (1 / 12) (-1 / 24) (-1 / 12) (1 / 24), s 0 (-2 / 3) (2 / 3) (1 / 6) (-1 / 6), s 1 0 (-5 / 4) 0 (1 / 4),
    s 0 (2 / 3) (2 / 3) (-1 / 6) (-1 / 6), s 0 (-1 / 12) (-1 / 24) (1 / 12) (1 / 24), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [s, lie_add, lie_smul, (T.continuous_matrix_intertwining u).2] <;> module
end AdjointGeneratingTriple

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem pairing_eq_zero_of_weight_sum_ne_zero_3 (C : LocalProjectiveCoordinates κ θ) {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : l + k ≠ 0) : κ u v = 0 := by
  have := C.exi_104 h u v
  simp only [a, b, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linarith)).resolve_left n
theorem AdjointGeneratingTriple.exists_bounded_local_ideal_expansion (T : AdjointGeneratingTriple e h f) (C : LocalProjectiveCoordinates κ θ) (a : ⁅h, u⁆ = l • u) (n : ∀ w, ⁅h, w⁆ = -l • w → κ w u = 0) : u = 0 := by
  have z : ∀ (k : ℝ) w, ⁅h, w⁆ = k • w → κ u w = 0 := fun k w b =>
    (eq_or_ne (l + k) 0).elim (fun c => (C.symm _ _).trans (n w (by rwa [neg_eq_of_add_eq_zero_right c]))) (pairing_eq_zero_of_weight_sum_ne_zero_3 C a b)
  obtain ⟨a, b, c, d, g, s, a1, evr_100, c1, d1, g1⟩ := T.exists_approx_of_decomposition_invariant (θ u)
  exact C.scalar_eq_zero_of_zero_map (by simp only [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, s, map_add, z _ _ a1, z _ _ evr_100, z _ _ c1, z _ _ d1, z _ _ g1, add_zero, neg_zero])
theorem AdjointGeneratingTriple.exists_weight_space_decomposition (T : AdjointGeneratingTriple e h f) (C : LocalProjectiveCoordinates κ θ) (n : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w u = 0) : ∃ b c d g : G, u = b + c + d + g ∧
    ⁅h, b⁆ = (-1 : ℝ) • b ∧ ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g ∧
      ((∀ w, ⁅h, w⁆ = (1 : ℝ) • w → κ w u = 0) → b = 0) := by
  obtain ⟨a, b, c, d, g, rfl, a1, evr_100, c1, d1, g1⟩ := T.exists_approx_of_decomposition_invariant u
  obtain rfl : a = 0 := T.exists_bounded_local_ideal_expansion C a1 fun w m => by
    rw [neg_neg] at m
    simpa [pairing_eq_zero_of_weight_sum_ne_zero_3 C m evr_100 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C m c1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C m d1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C m g1 (by norm_num)] using n w m
  exact ⟨b, c, d, g, by rw [zero_add], evr_100, c1, d1, g1, fun n => T.exists_bounded_local_ideal_expansion C evr_100 fun w m => by
    rw [neg_neg] at m
    simpa [pairing_eq_zero_of_weight_sum_ne_zero_3 C m c1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C m d1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C m g1 (by norm_num)] using n w m⟩
theorem AdjointGeneratingTriple.lift (T : AdjointGeneratingTriple e h f) (C : LocalProjectiveCoordinates κ θ) (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v)
    (n : ∀ w, ⁅h, w⁆ = (1 : ℝ) • w ∨ ⁅h, w⁆ = (2 : ℝ) • w → κ w (θ (h + u + v)) = 0) : θ (h + u + v) = -(h + u + v) := by
  obtain ⟨b', c, d, g, s, -, c1, d1, g1, z⟩ := T.exists_weight_space_decomposition C fun w m => n w (.inr m)
  obtain rfl := z fun w m => n w (.inl m)
  have h0 : ⁅h, h⁆ = (0 : ℝ) • h := by simp
  have t : ∀ w : G, ⁅h, w⁆ = (2 : ℝ) • w → ⁅h + u + v, w⁆ = (2 : ℝ) • w ∧ ⁅θ (h + u + v), w⁆ = ⁅c, w⁆ := fun w m => by
    simp [s, m, T.exi_138 a m (by norm_num), T.exi_138 b m (by norm_num), T.exi_138 d1 m (by norm_num), T.exi_138 g1 m (by norm_num), -map_add]
  have k : ⁅c, e⁆ + (2 : ℝ) • e = 0 := C.scalar_eq_zero_of_zero_map (by
    have m : ⁅h, ⁅c, e⁆ + (2 : ℝ) • e⁆ = (2 : ℝ) • (⁅c, e⁆ + (2 : ℝ) • e) := by rw [lie_add, lie_eigenvalue_add c1 T.he, lie_smul, T.he]; module
    have := C.adjoint_complexity_bound (θ (h + u + v)) e (⁅c, e⁆ + (2 : ℝ) • e)
    rw [C.sq, (t _ m).1, (t _ T.he).2, map_smul] at this
    rw [map_add (ApproximateQuadraticForm κ θ), LinearMap.add_apply, this, map_smul (ApproximateQuadraticForm κ θ), LinearMap.smul_apply, neg_add_cancel])
  have mul_106 : κ h (h + c) = 0 := by
    have := C.exi_104 e f (h + c)
    rw [T.lie_generators_eq_smul, ← lie_skew, add_lie, T.he, add_comm _ ⁅c, e⁆, k] at this
    simpa using this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : κ (h + u + v) (h + u + v + θ (h + u + v)) = 0 := by
    rw [s]
    rw [map_add] at mul_106
    simp [pairing_eq_zero_of_weight_sum_ne_zero_3 C h0 a, pairing_eq_zero_of_weight_sum_ne_zero_3 C h0 b, pairing_eq_zero_of_weight_sum_ne_zero_3 C h0 d1, pairing_eq_zero_of_weight_sum_ne_zero_3 C h0 g1, pairing_eq_zero_of_weight_sum_ne_zero_3 C a h0, pairing_eq_zero_of_weight_sum_ne_zero_3 C b h0, pairing_eq_zero_of_weight_sum_ne_zero_3 C a c1, pairing_eq_zero_of_weight_sum_ne_zero_3 C b c1, mul_106,
      pairing_eq_zero_of_weight_sum_ne_zero_3 C a a, pairing_eq_zero_of_weight_sum_ne_zero_3 C b b, pairing_eq_zero_of_weight_sum_ne_zero_3 C a d1, pairing_eq_zero_of_weight_sum_ne_zero_3 C b g1, pairing_eq_zero_of_weight_sum_ne_zero_3 C a b (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C b a (by norm_num),
      pairing_eq_zero_of_weight_sum_ne_zero_3 C a g1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C b d1 (by norm_num)]
  generalize h + u + v = H at *
  refine eq_neg_of_add_eq_zero_right (C.scalar_eq_zero_of_zero_map ?_)
  have : θ (H + θ H) = H + θ H := by rw [map_add, C.sq, add_comm]
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, this, map_add κ, LinearMap.add_apply, C.iso, this, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, add_zero, neg_zero]

structure WittCoordinateLift (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) : Prop extends LocalProjectiveCoordinates κ θ where
  exists_rational_intertwiner_of_weight_vanishing : ∀ u, θ u = u + (2 : ℝ) • ⁅y, ⁅y, u⁆⁆
  valuation_det_le_of_span : ∀ u : G, ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = -⁅y, u⁆
namespace WittCoordinateLift
variable (P : WittCoordinateLift κ θ y)
include P
theorem sum_vanishes_iff_on_uniqueness_sets (u : G) : θ ⁅y, u⁆ = -⁅y, u⁆ := by rw [P.exists_rational_intertwiner_of_weight_vanishing, P.valuation_det_le_of_span]; module
theorem matrix_condition_quadratic_update (u v : G) : ApproximateQuadraticForm κ θ u ⁅y, v⁆ = κ u ⁅y, v⁆ := by rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, P.sum_vanishes_iff_on_uniqueness_sets, map_neg, neg_neg]
theorem eventually_bounded_family_relation_of_mem_adjoin (u : G) : ApproximateQuadraticForm κ θ u u = 2 * ApproximateQuadraticForm κ θ ⁅y, u⁆ ⁅y, u⁆ - κ u u := by
  rw [P.matrix_condition_quadratic_update, P.exi_104, LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, P.exists_rational_intertwiner_of_weight_vanishing, map_add, map_smul, smul_eq_mul]; ring
theorem definable_formula_exists_arrays (u : G) : ApproximateQuadraticForm κ θ ⁅y, ⁅y, u⁆⁆ ⁅y, ⁅y, u⁆⁆ = ApproximateQuadraticForm κ θ ⁅y, u⁆ ⁅y, u⁆ := by rw [P.matrix_condition_quadratic_update, P.matrix_condition_quadratic_update, P.exi_104, P.valuation_det_le_of_span, map_neg, neg_neg]
theorem exi_106 (T : AdjointGeneratingTriple e h f) {c : G} (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v) (d : ⁅h, c⁆ = (2 : ℝ) • c)
    (m : ⁅y, h + u + v - ⁅y, c⁆⁆ = 0) : θ (h + u + v) = -(h + u + v) := T.lift P.toLocalProjectiveCoordinates a b fun w n => by
  obtain ⟨l, analytic_at_of_local_condition, n⟩ : ∃ l : ℝ, 0 < l ∧ ⁅h, w⁆ = l • w := n.elim (⟨1, one_pos, ·⟩) (⟨2, two_pos, ·⟩)
  have := P.exi_104 c w y
  rw [T.exi_138 d n (by linarith), ← lie_skew c] at this
  rw [lie_sub, sub_eq_zero] at m
  rw [P.exists_rational_intertwiner_of_weight_vanishing, m, P.valuation_det_le_of_span]
  simpa [pairing_eq_zero_of_weight_sum_ne_zero_3 P.toLocalProjectiveCoordinates n (k := 0) (v := h) (by simp) (by linarith), pairing_eq_zero_of_weight_sum_ne_zero_3 P.toLocalProjectiveCoordinates n a (by linarith),
    pairing_eq_zero_of_weight_sum_ne_zero_3 P.toLocalProjectiveCoordinates n b (by linarith)] using this.symm
variable [FiniteDimensional ℝ G]
theorem star (T : AdjointGeneratingTriple e h f) (hy : ∀ a m w : G, ⁅y, m⁆ = a → ⁅y, a⁆ = -m → ⁅h, w⁆ = (1 : ℝ) • w → ∀ ε > 0, ∃ (t : ℝ) (θ' : G →ₗ[ℝ] G),
    LocalProjectiveCoordinates κ θ' ∧ ApproximateQuadraticForm κ θ' w w ≤ ε ∧ θ' (m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆) = -(m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆)) :
    ∃ u v c : G, ⁅h, u⁆ = (1 : ℝ) • u ∧ ⁅h, v⁆ = (2 : ℝ) • v ∧ ⁅h, c⁆ = (2 : ℝ) • c ∧ ⁅y, h + u + v - ⁅y, c⁆⁆ = 0 := by
  have C := P.toLocalProjectiveCoordinates
  obtain ⟨_, ⟨_, r1, rfl⟩, o⟩ := P.proj ((ev h 1 ⊔ ev h 2 ⊔ (ev h 2).map (ad y)).map (ad y)) ⁅y, h⁆
  obtain ⟨_, r2, _, ⟨c, c1, rfl⟩, rfl⟩ := Submodule.mem_sup.1 r1
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r2
  refine ⟨-u, -v, c, mem_matrix_space_eval.1 (neg_mem u1), mem_matrix_space_eval.1 (neg_mem v1), mem_matrix_space_eval.1 c1, ?_⟩
  have e1 : ⁅y, h⁆ - ad y (u + v + ad y c) = ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    simp only [LieAlgebra.ad_apply, ← lie_sub]; congr 1; abel
  have ist_100 : ApproximateQuadraticForm κ θ ⁅y, h⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ = ApproximateQuadraticForm κ θ ⁅y, h + -u + -v - ⁅y, c⁆⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    rw [← e1, map_sub (ApproximateQuadraticForm κ θ), LinearMap.sub_apply, o _ ⟨_, r1, rfl⟩, sub_zero]
  rw [e1] at o
  generalize h + -u + -v - ⁅y, c⁆ = z at *
  have extend_integer_vector : ∀ w ∈ ev h 1 ⊔ ev h 2, κ w ⁅y, ⁅y, z⁆⁆ = 0 := fun w n => by
    simpa [P.matrix_condition_quadratic_update, P.exi_104] using o _ ⟨w, Submodule.mem_sup_left n, rfl⟩
  have om : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w ⁅y, z⁆ = 0 := fun w n => by
    simpa [P.matrix_condition_quadratic_update, P.exi_104, P.valuation_det_le_of_span, -lie_skew] using o _ ⟨_, Submodule.mem_sup_right ⟨w, mem_matrix_space_eval.2 n, rfl⟩, rfl⟩
  obtain ⟨b, a0, a1, a2, uniform_bound_self_adjoint_integral_matrix, -, h_loc_23662, h_loc_24500, h_le_428, k⟩ := T.exists_weight_space_decomposition C fun w n => extend_integer_vector w (Submodule.mem_sup_right (mem_matrix_space_eval.2 n))
  obtain rfl := k fun w n => extend_integer_vector w (Submodule.mem_sup_left (mem_matrix_space_eval.2 n))
  obtain ⟨b, m0, m1, dot_product_singleton_words, cont_diff_at_smul_fderiv_apply, evr_100, h_loc_15901, card_budget_le, h_arg_14793, k⟩ := T.exists_weight_space_decomposition C om
  have complex_linear_part_basis : ⁅h, ⁅e, ⁅y, ⁅y, z⁆⁆⁆⁆ = (2 : ℝ) • ⁅e, ⁅y, ⁅y, z⁆⁆⁆ := by
    simpa [uniform_bound_self_adjoint_integral_matrix, T.exi_138 T.he h_loc_24500 (by norm_num), T.exi_138 T.he h_le_428 (by norm_num)] using T.up h_loc_23662
  have em : ⁅e, ⁅e, ⁅y, z⁆⁆⁆ = 0 := by
    simp [cont_diff_at_smul_fderiv_apply, T.exi_138 T.he (T.up evr_100) (by norm_num), T.exi_138 T.he (T.up h_loc_15901) (by norm_num), T.exi_138 T.he card_budget_le (by norm_num),
      T.exi_138 T.he h_arg_14793 (by norm_num)]
  obtain rfl := k fun w n => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (le_of_forall_pos_le_add fun ε ε0 => by
    have nn := (C.dot_mul_vec_nonneg_of_mem ⁅y, z⁆).trans_eq (P.matrix_condition_quadratic_update _ _)
    obtain ⟨t, θ', C', q, p⟩ := hy _ _ w rfl (P.valuation_det_le_of_span z) n (ε / (κ ⁅y, z⁆ ⁅y, z⁆ + 1)) (by positivity)
    rw [em, smul_zero, sub_zero] at p
    have := C'.exists_uniform_bound_of_small_sq_integral w (⁅y, z⁆ + t • ⁅e, ⁅y, ⁅y, z⁆⁆⁆)
    rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq _ (_ + _), LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq _ (_ + _), p] at this
    simp only [map_neg, neg_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, pairing_eq_zero_of_weight_sum_ne_zero_3 C n complex_linear_part_basis (by norm_num),
      pairing_eq_zero_of_weight_sum_ne_zero_3 C complex_linear_part_basis complex_linear_part_basis (by norm_num), om _ complex_linear_part_basis, C.symm ⁅y, z⁆ ⁅e, _⁆, smul_zero, add_zero] at this
    rw [le_div_iff₀ (by positivity)] at q
    nlinarith [C'.dot_mul_vec_nonneg_of_mem w]) (sq_nonneg _))
  obtain ⟨_, r, o⟩ := P.proj (ev h 1 ⊔ ev h 2) h
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r
  have mem_subfield_of_algebraic_sequence := mem_matrix_space_eval.1 (neg_mem u1)
  have v2 := mem_matrix_space_eval.1 (neg_mem v1)
  have H := T.lift C mem_subfield_of_algebraic_sequence v2 fun w n => by
    have := o w (n.elim (fun n => Submodule.mem_sup_left (mem_matrix_space_eval.2 n)) fun n => Submodule.mem_sup_right (mem_matrix_space_eval.2 n))
    rwa [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, neg_eq_zero, show h - (u + v) = h + -u + -v by abel] at this
  have map_zeta_ratio_inv_action : ⁅h + -u + -v, ⁅y, z⁆⁆ = 0 := C.scalar_eq_zero_of_zero_map (by
    have s : ⁅h + -u + -v, ⁅y, z⁆⁆ = (m1 + ⁅-u, m0⁆) + ((2 : ℝ) • dot_product_singleton_words + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      simp only [cont_diff_at_smul_fderiv_apply, add_lie, lie_add, zero_add, h_loc_15901, card_budget_le, h_arg_14793, T.exi_138 mem_subfield_of_algebraic_sequence h_arg_14793 (by norm_num), T.exi_138 v2 card_budget_le (by norm_num),
        T.exi_138 v2 h_arg_14793 (by norm_num)]
      module
    have s1 : ⁅h, m1 + ⁅-u, m0⁆⁆ = (1 : ℝ) • (m1 + ⁅-u, m0⁆) := by rw [lie_add, card_budget_le, lie_eigenvalue_add mem_subfield_of_algebraic_sequence h_loc_15901]; module
    have s2 : ⁅h, (2 : ℝ) • dot_product_singleton_words + ⁅-u, m1⁆ + ⁅-v, m0⁆⁆ = (2 : ℝ) • ((2 : ℝ) • dot_product_singleton_words + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      rw [lie_add, lie_add, lie_smul, h_arg_14793, lie_eigenvalue_add mem_subfield_of_algebraic_sequence card_budget_le, lie_eigenvalue_add v2 h_loc_15901]; module
    rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.lie, H, P.sum_vanishes_iff_on_uniqueness_sets, neg_lie, lie_neg, neg_neg, s, map_add, map_add κ, LinearMap.add_apply, LinearMap.add_apply,
      pairing_eq_zero_of_weight_sum_ne_zero_3 C s1 s1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C s1 s2 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C s2 s1 (by norm_num), pairing_eq_zero_of_weight_sum_ne_zero_3 C s2 s2 (by norm_num)]
    simp)
  have determinant_product_equations_of_fintype := C.exi_104 ⁅y, z⁆ (h + -u + -v) y
  rw [← lie_skew ⁅y, z⁆ (_ + _), map_zeta_ratio_inv_action, ← lie_skew ⁅y, z⁆ y] at determinant_product_equations_of_fintype
  refine C.scalar_eq_zero_of_zero_map ?_
  rw [← ist_100, P.matrix_condition_quadratic_update, P.exi_104]
  simpa [extend_integer_vector u (Submodule.mem_sup_left u1), extend_integer_vector v (Submodule.mem_sup_right v1), -lie_skew] using determinant_product_equations_of_fintype.symm
end WittCoordinateLift

theorem qua_113 [FiniteDimensional ℝ G] (C : LocalProjectiveCoordinates κ θ) {B : ℝ} (b : ∀ v, ApproximateQuadraticForm κ θ ⁅u, v⁆ ⁅u, v⁆ ≤ B * ApproximateQuadraticForm κ θ v v) :
    ApproximateQuadraticForm κ θ u u ≤ finrank ℝ G * B := by
  let _ := C.exists_quartic_duplication_matrix.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.exists_quartic_duplication_matrix.toCore
  let o := stdOrthonormalBasis ℝ G
  have e : ApproximateQuadraticForm κ θ (θ u) (θ u) = ∑ i, ApproximateQuadraticForm κ θ ⁅θ (θ u), o i⁆ ⁅θ (θ u), o i⁆ := by
    rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.tr, LinearMap.trace_eq_sum_inner _ o, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.approximate_quadratic_form_comm _ _).trans (C.adjoint_complexity_bound _ _ _))
  rw [← C.approximate_quadratic_form_invariant, e, C.sq]
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => (b _).trans_eq ?_).trans_eq (by simp)
  rw [show ApproximateQuadraticForm κ θ (o i) (o i) = 1 from (real_inner_self_eq_norm_sq (o i)).trans (by rw [o.norm_eq_one, one_pow]), mul_one]
theorem map_aeval_eq_aeval_map_of_compatible (C : LocalProjectiveCoordinates κ θ) : ∃ q : Seminorm ℝ G, ∀ u, q u ^ 2 = ApproximateQuadraticForm κ θ u u := by
  let _ := C.exists_quartic_duplication_matrix.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.exists_quartic_duplication_matrix.toCore
  exact ⟨normSeminorm ℝ G, fun u => (real_inner_self_eq_norm_sq u).symm⟩

omit [LieRing G] [LieAlgebra ℝ G] in
theorem bound_of_iterated_improvement {S : G → Prop} {φ ν : G → ℝ} {B c : ℝ} (n : ∀ u, 0 ≤ ν u) (constantZero_1 : 0 ≤ B) (c0 : 0 ≤ c) (a : ∀ u, S u → φ u ≤ B * ν u)
    (s : ∀ b, 0 ≤ b → (∀ u, S u → φ u ≤ b * ν u) → ∀ u, S u → φ u ≤ (b / 2 + c) * ν u) (m : S u) : φ u ≤ (1 + 2 * c) * ν u := by
  have k : ∀ j : ℕ, ∀ u, S u → φ u ≤ (B / 2 ^ j + 2 * c) * ν u := fun j => by
    induction j with
    | zero => exact fun u m => (a u m).trans (mul_le_mul_of_nonneg_right (by simpa) (n u))
    | succ j i => exact fun u m => (s _ (by positivity) i u m).trans_eq (by ring)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B one_lt_two
  exact (k j u m).trans (mul_le_mul_of_nonneg_right (add_le_add_left ((div_le_one (by positivity)).2 hj.le) _) (n u))

theorem quadratic_form_seminorm_estimate (P : WittCoordinateLift κ θ y) (T : AdjointGeneratingTriple e h f) (ν : Seminorm ℝ G) {c t : ℝ} (c1 : 1 ≤ c) (t0 : 0 ≤ t)
    (exists_integral_commutator_expansion : ∀ a b, ν ⁅a, b⁆ ≤ c * (ν a * ν b)) (valuation_specialization_of_integral_generator : ∀ a, -κ a a ≤ (c * ν a) ^ 2) (h_loc_2896 : ApproximateQuadraticForm κ θ y y ≤ c ^ 2)
    (ne : ∀ u, ν ⁅e, u⁆ ≤ c * ν u) (exists_extension_matrix_data : ∀ u, ν ⁅f, u⁆ ≤ c * ν u)
    (hy : ∀ u m, m = ⁅y, u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆⁆ → ApproximateQuadraticForm κ θ m m ≤ (c * ν u) ^ 2) (l : ℤ)
    (a : ⁅h, w⁆ = (l : ℝ) • w) : ApproximateQuadraticForm κ θ w w * (1 + t) ^ l ≤ 200 * c ^ 10 * ν w ^ 2 := by
  have C := P.toLocalProjectiveCoordinates
  obtain ⟨q, hq⟩ := map_aeval_eq_aeval_map_of_compatible C
  obtain ⟨p, hp⟩ : ∃ p : Seminorm ℝ G, ∀ u, p u = q ⁅y, u⁆ := ⟨q.comp (ad y), fun _ => rfl⟩
  have c0 : 0 ≤ c := by linarith
  have n0 := apply_nonneg ν
  have p0 := apply_nonneg p
  have q0 := apply_nonneg q
  have local_congruence_of_intertwining : ∀ {i j : ℕ} {z : ℝ}, i ≤ j → 0 ≤ z → c ^ i * z ≤ c ^ j * z := fun l z => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 l) z
  have cs : ∀ u v, |ApproximateQuadraticForm κ θ u v| ≤ q u * q v := fun u v => abs_le_of_sq_le_sq' (by rw [mul_pow, hq, hq]; exact C.exists_uniform_bound_of_small_sq_integral u v) (by positivity) |> abs_le.2
  have qq : ∀ u, q u ^ 2 = 2 * p u ^ 2 - κ u u := fun u => by rw [hp, hq, hq, P.eventually_bounded_family_relation_of_mem_adjoin]
  have integral_matrix_cast_eq : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → k ≠ 0 → ApproximateQuadraticForm κ θ u u = 2 * p u ^ 2 := fun a k => by
    rw [← hq, qq, pairing_eq_zero_of_weight_sum_ne_zero_3 C a a (add_self_eq_zero.not.2 k), sub_zero]
  have pj : ∀ u, p ⁅y, u⁆ = p u := fun u => (sq_eq_sq₀ (p0 _) (p0 _)).1 (by rw [hp, hp, hq, hq, P.definable_formula_exists_arrays])
  have st : ∀ (r : Seminorm ℝ G) u, r (t • u) = t * r u := fun r u => by rw [map_smul_eq_mul, Real.norm_of_nonneg t0]
  have hy : ∀ u, p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆) ≤ c * ν u := fun u =>
    (sq_le_sq₀ (p0 _) (by positivity)).1 (by rw [hp, hq]; exact hy u _ rfl)
  have exi_200 : ∀ u, p u ≤ t ^ 2 / 2 * p ⁅e, ⁅e, u⁆⁆ + t * p ⁅e, u⁆ + c * ν u := fun u => by
    have a := le_map_add_map_sub p u ((t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆)
    have b := le_map_add_map_sub p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆) ⁅y, t • ⁅e, u⁆⁆
    rw [pj, st] at b
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at a
    linarith [hy u]
  have integral_parameter_le : ∀ v, ⁅e, ⁅e, v⁆⁆ = 0 → (t * p ⁅e, v⁆) ^ 2 ≤ c * (t * q ⁅v, ⁅e, v⁆⁆) + c * ν v * (t * p ⁅e, v⁆) := fun v z => by
    have k := hy v
    rw [z, smul_zero, sub_zero] at k
    rw [← st p, ← st q, ← lie_smul t v]
    generalize t • ⁅e, v⁆ = w at *
    obtain ⟨d, rfl⟩ : ∃ d, v = d + ⁅y, w⁆ := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [add_sub_cancel_right] at k
    have a := (abs_le.1 (cs ⁅d + ⁅y, w⁆, w⁆ y)).2
    have b := (abs_le.1 (cs ⁅y, ⁅y, d⁆⁆ ⁅y, w⁆)).2
    have mixed_anticommutator_eq_scaled_delta : q y ≤ c := (sq_le_sq₀ (q0 _) c0).1 ((hq y).trans_le h_loc_2896)
    rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, P.exists_rational_intertwiner_of_weight_vanishing, lie_self, lie_zero, smul_zero, add_zero, C.exi_104, neg_neg, ← lie_skew, lie_add, map_neg, map_add] at a
    rw [← hp, ← hp, pj, P.matrix_condition_quadratic_update, C.symm, C.exi_104, P.valuation_det_le_of_span, map_neg, neg_neg] at b
    have g : p w ^ 2 = -κ w ⁅y, ⁅y, w⁆⁆ := by rw [hp, hq, P.matrix_condition_quadratic_update, C.exi_104]
    nlinarith [mul_le_mul_of_nonneg_left mixed_anticommutator_eq_scaled_delta (q0 ⁅d + ⁅y, w⁆, w⁆), mul_le_mul_of_nonneg_right k (p0 w)]
  have hi : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → 0 < k → p u ≤ c * ν u := fun {_ u} a k => by
    simpa [T.exi_138 T.he a (by linarith)] using exi_200 u
  have twm_100 : ∀ {u}, ⁅h, u⁆ = (2 : ℝ) • u → t * p u ≤ 5 * c ^ 3 * ν u := fun {u} m =>
    (bound_of_iterated_improvement (S := fun u => ⁅h, u⁆ = (2 : ℝ) • u) (φ := fun u => t * p u) (B := t * c) (c := 2 * c ^ 3) n0 (by positivity) (by positivity)
      (fun u m => (mul_le_mul_of_nonneg_left (hi m two_pos) t0).trans_eq (by ring)) (fun b exi_122 i u m => by
        obtain ⟨v, v0, ev, integral_field_realization_norm_of_coords⟩ : ∃ v : G, ⁅h, v⁆ = (0 : ℝ) • v ∧ ⁅e, v⁆ = u ∧ ν v ≤ c * ν u := ⟨(2⁻¹ : ℝ) • ⁅f, u⁆, by simp [T.exi_145 m],
          by simp [T.raising_lowering_eq_weight_smul m two_pos], by rw [map_smul_eq_mul]; norm_num; linarith [exists_extension_matrix_data u, n0 ⁅f, u⁆]⟩
        have k := integral_parameter_le v (by rw [ev, T.exi_138 T.he m (by norm_num)])
        have m' := lie_eigenvalue_add v0 m
        rw [ev] at k
        rw [zero_add] at m'
        have a1 : q ⁅v, u⁆ ≤ 2 * p ⁅v, u⁆ := (sq_le_sq₀ (q0 _) (by positivity)).1 (by rw [hq, integral_matrix_cast_eq m' two_ne_zero]; nlinarith)
        have a2 : t * q ⁅v, u⁆ ≤ 2 * (b * (c * (c * ν u * ν u))) := (mul_le_mul_of_nonneg_left a1 t0).trans (by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left ((i _ m').trans (by gcongr; exact (exists_integral_commutator_expansion _ _).trans (by gcongr))) two_pos.le)
        have a3 : c * ν v ≤ c ^ 3 * ν u := (mul_le_mul_of_nonneg_left integral_field_realization_norm_of_coords c0).trans (by linarith [local_congruence_of_intertwining (i := 2) (j := 3) (by norm_num) (n0 u)])
        have base_change_morphism : 0 ≤ t * p u := by positivity
        have z0 : 0 ≤ c ^ 3 * ν u := by positivity
        have evr_100 : 0 ≤ b * ν u := by positivity
        have mul_106 : (t * p u) ^ 2 ≤ 2 * (b * ν u) * (c ^ 3 * ν u) + c ^ 3 * ν u * (t * p u) := by
          linarith [mul_le_mul_of_nonneg_left a2 c0, mul_le_mul_of_nonneg_right a3 base_change_morphism]
        rw [show (b / 2 + 2 * c ^ 3) * ν u = b * ν u / 2 + 2 * (c ^ 3 * ν u) by ring]
        generalize t * p u = φ at *
        generalize c ^ 3 * ν u = z at *
        generalize b * ν u = b at *
        by_contra! g
        nlinarith [sq_nonneg (b / 2 - z), mul_self_lt_mul_self (by positivity : 0 ≤ b / 2 + z) (by linarith : b / 2 + z < φ - z)]) m).trans
      (by linarith [local_congruence_of_intertwining (i := 0) (j := 3) (by norm_num) (n0 u)])
  have wei_121 : ∀ {u}, ⁅h, u⁆ = (0 : ℝ) • u → p u ≤ 6 * c ^ 4 * ν u ∧ q u ≤ 13 * c ^ 4 * ν u := fun {u} m => by
    have m' := T.up m
    rw [add_zero] at m'
    have a := exi_200 u
    rw [T.exi_138 T.he m' (by norm_num), map_zero] at a
    have b := local_congruence_of_intertwining (i := 1) (j := 4) (by norm_num) (n0 u)
    have d : q u ≤ 2 * p u + c * ν u := (sq_le_sq₀ (q0 _) (by positivity)).1 (by
      nlinarith [qq u, valuation_specialization_of_integral_generator u, mul_nonneg (p0 u) (mul_nonneg c0 (n0 u))])
    constructor <;> linarith [twm_100 m', mul_le_mul_of_nonneg_left (ne u) (pow_nonneg c0 3)]
  have tez_100 : ∀ {v}, ⁅h, v⁆ = (-1 : ℝ) • v → t * p ⁅e, v⁆ ^ 2 ≤ 14 * c ^ 7 * ν v ^ 2 := fun {v} m => by
    have m' := T.up m
    have k := integral_parameter_le v (T.exi_138 T.he m' (by norm_num))
    have a : q ⁅v, ⁅e, v⁆⁆ ≤ 13 * c ^ 4 * (c * (ν v * (c * ν v))) :=
      (wei_121 (by simpa [show (-1 : ℝ) + (2 + -1) = 0 by norm_num] using lie_eigenvalue_add m m')).2.trans (by gcongr; exact (exists_integral_commutator_expansion _ _).trans (by gcongr; exact ne v))
    have b : p ⁅e, v⁆ ≤ c * (c * ν v) := (hi m' (by norm_num)).trans (by gcongr; exact ne v)
    rcases t0.eq_or_lt with rfl | t1
    · rw [zero_mul]; positivity
    refine le_of_mul_le_mul_left ?_ t1
    linarith [mul_le_mul_of_nonneg_left a (mul_nonneg c0 t0), mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg c0 (n0 v)) t0),
      local_congruence_of_intertwining (i := 3) (j := 7) (by norm_num) (mul_nonneg t0 (sq_nonneg (ν v)))]
  have s0 := sq_nonneg (ν w)
  have t1 : 0 < 1 + t := by linarith
  by_cases g : 2 < |l|
  · rw [T.wei_121 a (by exact_mod_cast g)]; simp
  obtain ⟨g1, g2⟩ := abs_le.1 (not_lt.1 g)
  interval_cases l <;> push_cast at a
  · have m := T.up a
    rw [add_neg_cancel] at m
    have m' := T.up m
    rw [add_zero] at m'
    have b : p w ≤ 9 * (c ^ 5 * ν w) * (1 + t) := by
      have x := (twm_100 m').trans (show _ ≤ 5 * c ^ 3 * (c * (c * ν w)) by gcongr; exact (ne _).trans (by gcongr; exact ne w))
      have x' := (wei_121 m).1.trans (show _ ≤ 6 * c ^ 4 * (c * ν w) by gcongr; exact ne w)
      linarith [exi_200 w, mul_le_mul_of_nonneg_left x t0, mul_le_mul_of_nonneg_left x' t0, local_congruence_of_intertwining (i := 1) (j := 5) (by norm_num) (n0 w),
        mul_nonneg (pow_nonneg c0 5) (n0 w), mul_nonneg (mul_nonneg (pow_nonneg c0 5) (n0 w)) t0]
    rw [integral_matrix_cast_eq a (by norm_num), zpow_neg, zpow_ofNat, mul_inv_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (c ^ 5 * ν w * (1 + t))]
  · have b := exi_200 w
    rw [T.exi_138 T.he (T.up a) (by norm_num), map_zero, mul_zero, zero_add] at b
    rw [integral_matrix_cast_eq a (by norm_num), zpow_neg_one, mul_inv_le_iff₀ t1]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (t * p ⁅e, w⁆ - c * ν w), mul_le_mul_of_nonneg_left (tez_100 a) t0,
      local_congruence_of_intertwining (i := 2) (j := 10) (by norm_num) s0, local_congruence_of_intertwining (i := 7) (j := 10) (by norm_num) (mul_nonneg t0 s0),
      mul_nonneg (pow_nonneg c0 10) s0, mul_nonneg (pow_nonneg c0 10) (mul_nonneg t0 s0)]
  · rw [zpow_zero, mul_one, ← hq]
    linarith [pow_le_pow_left₀ (q0 w) (wei_121 a).2 2, local_congruence_of_intertwining (i := 8) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b := tez_100 (v := ⁅f, w⁆) (by rw [T.exi_145 a]; norm_num)
    rw [T.raising_lowering_eq_weight_smul a one_pos, one_smul] at b
    rw [integral_matrix_cast_eq a one_ne_zero, zpow_one]
    linarith [pow_le_pow_left₀ (p0 w) (hi a one_pos) 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n0 _) (exists_extension_matrix_data w) 2) (pow_nonneg c0 7),
      local_congruence_of_intertwining (i := 2) (j := 10) (by norm_num) s0, local_congruence_of_intertwining (i := 9) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b : p w * (1 + t) ≤ 6 * c ^ 3 * ν w := by linarith [twm_100 a, hi a two_pos, local_congruence_of_intertwining (i := 1) (j := 3) (by norm_num) (n0 w)]
    rw [integral_matrix_cast_eq a two_ne_zero, zpow_ofNat]
    linarith [pow_le_pow_left₀ (by positivity) b 2, local_congruence_of_intertwining (i := 6) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.bounded_span_condition
