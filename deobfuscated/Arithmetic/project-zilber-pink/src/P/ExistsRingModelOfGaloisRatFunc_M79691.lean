import P.IsIntegralOfPrimeLocalTests_M87970
import P.ThetaLevelHypotheses_M10256
import P.FgAdjoinAndIsTranscendenceBasis_M18852
set_option autoImplicit false
namespace differential_continuity_condition.ControlledDifferentialFactorization
open Matrix Complex Set differential_continuity_condition.OrthogonalCoordinateConditions differential_continuity_condition.intermediate_field_matrix_condition_8 differential_continuity_condition.matrix_descent_1
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie exists_uniform_specialization_bounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {Λ Γ : Subgroup G}
  {f f' : WittCoordinateLift g → ℂ} {W : Set (WittCoordinateLift g)}

theorem projection_of_general_position {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', evr_100, blm_100⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, def_100, par_102⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f def_100 f' evr_100 c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => blm_100 (v ▸ z)) fun v => par_102 x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem gram_form_const_eq_zero_shift (c : ℂ) : IsForm_1 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem homogenize_mul_1 (h : IsForm_1 𝔥 a j w Λ k f) (h' : IsForm_1 𝔥 a j w Λ l f') : IsForm_1 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.scaled_span_pow_mul_mem
  obtain ⟨C', n', b'⟩ := h'.scaled_span_pow_mul_mem
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := det_im_pos t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem form_add_period (h : IsForm_1 𝔥 a j w Λ k f) (h' : IsForm_1 𝔥 a j w Λ k f') : IsForm_1 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.scaled_span_pow_mul_mem
  obtain ⟨C', n', b'⟩ := h'.scaled_span_pow_mul_mem
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (det_im_pos t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (trace_transpose_mul_nonneg Y)
  have evr_100 := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have blm_100 := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have def_100 : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right def_100 p]
theorem mem_closure_empty_iff_algebraic : Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) ∅ :=
  closed_iff_separated_by_functions.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, gram_form_const_eq_zero_shift 1⟩, one_ne_zero, nofun⟩⟩
theorem specialization_bound_union (Y Z : Set (WittCoordinateLift g)) (y : Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) Y) (z : Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) Z) :
    Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) (Y ∪ Z) :=
  closed_iff_separated_by_functions.2 ⟨union_subset (closed_iff_separated_by_functions.1 y).1 (closed_iff_separated_by_functions.1 z).1, fun x u n =>
    let ⟨_, ⟨_, evr_100⟩, blm_100, def_100⟩ := (closed_iff_separated_by_functions.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (closed_iff_separated_by_functions.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, homogenize_mul_1 evr_100 c1⟩, mul_ne_zero blm_100 c2, fun σ v => mul_eq_zero.2 (v.imp (def_100 σ) (curve_point_vanishing_of_fiber_hypotheses σ))⟩⟩

variable (d : ApproximateRootTranslations 𝔥 a j w)
include d
theorem invariant_subspace_of_filtration (h : Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨action_mem_domain d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem translate_preserves_form (n : Λ.Normal) (h : IsForm_1 𝔥 a j w Λ k f) (γ : G) : IsForm_1 𝔥 a j w Λ k (height_estimate_of_quartic_duplication a j k f γ) :=
  have b := translate_preserves_graded_generators d ⟨h.holo, h.scaled_span_pow_mul_mem⟩ γ
  ⟨b.1, fun δ u τ t => by rw [slash_action_transform d γ δ t, slash_action_eq_of_coset d h (n.conj_mem δ u γ) t], b.2⟩
theorem closed_translate_of_normal (n : Λ.Normal) (h : Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) W) (γ : G) :
    Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := closed_iff_separated_by_functions.1 h
  refine closed_iff_separated_by_functions.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ action_mem_domain d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := h2 _ (action_mem_domain d γ⁻¹ u) fun v => z ⟨_, v, action_inv_cancel_of_approximate_translations d γ u⟩
  refine ⟨_, ⟨k, translate_preserves_form d n f1 γ⁻¹⟩, mt (specialization_ne_of_nonzero d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [specialization_ne_of_nonzero d _ (action_mem_domain d γ (h1 v)), inv_action_action_eq_self d γ (h1 v)]
  exact map_ring_bifiltration_exp_mul_exp y v
theorem exists_stable_lattice_span (n : Λ.Normal) (group_action_of_lie_data : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (WittCoordinateLift g)) :
    Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Γ) W ↔ Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) W ∧ exists_nsmul_mem_lattice_span a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.scaled_span_pow_mul_mem⟩, t.2⟩,
    (invariant_iff_forall_mem d (closed_iff_separated_by_functions.1 h).1).2 (invariant_subspace_of_filtration d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := closed_iff_separated_by_functions.1 h
  refine closed_iff_separated_by_functions.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := h2 p u z
  obtain ⟨F, ⟨evr_100, blm_100⟩, def_100⟩ := projection_of_general_position (𝒱 := {f | IsForm_1 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, map_ring_bifiltration_exp_mul_exp⟩
    (fun f u f' v c => ⟨form_add_period u.1 (zero_add k ▸ homogenize_mul_1 (gram_form_const_eq_zero_shift c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨translate_preserves_form d n f1 c.out, fun x t => (specialization_ne_of_nonzero d _ (h1 t)).2 (map_ring_bifiltration_exp_mul_exp _ ((invariant_iff_forall_mem d h1).1 e _ hc x t))⟩,
        fun v => f2 (action_inv_cancel_of_approximate_translations d c.out u ▸ (specialization_ne_of_nonzero d _ (action_mem_domain d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (isi_100 g 𝔥 G a j w d Λ F ⟨k, evr_100⟩).2 group_action_of_lie_data Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ blm_100 x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine def_100 _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, matrix_map_action_mul_1 d _ _ u, evr_100.inv _ (inv_mem s.2) _ (action_mem_domain d γ u), v2, mul_zero]
theorem invariant_uniform_domain (Γ : Subgroup G) : is_invariant_set a Γ (exists_uniform_specialization_bounds 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨action_mem_domain d γ u, fun δ _ => matrix_map_action_mul_1 d δ γ u⟩⟩
theorem exists_ring_model_of_galois_rat_func (n : Λ.Normal) (group_action_of_lie_data : Λ.FiniteIndex) : SeparatingFormFamily a Λ (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) (filtered_piece_le_homogeneous_image 𝔥 a j w ⊤) :=
  ⟨invariant_uniform_domain d ⊤, group_action_of_lie_data, mem_closure_empty_iff_algebraic, specialization_bound_union, fun _ h => closed_translate_of_normal d n h, fun _ h => invariant_subspace_of_filtration d h, exists_stable_lattice_span d n group_action_of_lie_data le_top⟩
theorem saturation_le_prime (le : Λ ≤ Γ) (h : W ⊆ exists_uniform_specialization_bounds 𝔥) : exists_nsmul_mem_lattice_span a Γ (exists_nsmul_mem_lattice_span a Λ W) = exists_nsmul_mem_lattice_span a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [matrix_map_action_mul_1 d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem orbit_image_of_sequence_subset (le : Λ ≤ Γ) (S' : Set (WittCoordinateLift g)) : dyadic_derivation_condition 𝔥 a Γ S' ↔ ∃ S, dyadic_derivation_condition 𝔥 a Λ S ∧ S' = exists_nsmul_mem_lattice_span a Γ S :=
  ⟨fun ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, e⟩ => ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩, e.trans (saturation_le_prime d le (Top.bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)).symm⟩,
    fun ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, e⟩, e'⟩ => ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, by rw [e', e, saturation_le_prime d le (Top.bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)]⟩⟩
theorem dyadic_condition_image (dom : local_conjugate_weight_compatibility) (n : Λ.Normal) (h : dyadic_derivation_condition 𝔥 a Λ W) (γ : G) : dyadic_derivation_condition 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩ := h
  obtain ⟨h_loc_10035, evr_100, blm_100⟩ := dom g 𝔥 G a j w d γ 𝔨 shifted_commutator_sandwich_eq_zero
  have m := Top.bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero
  refine ⟨h_loc_10035, evr_100, blm_100 ▸ mul_106.image _, blm_100 ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← matrix_map_action_mul_1 d _ _ (m u), ← matrix_map_action_mul_1 d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← matrix_map_action_mul_1 d _ _ (m u), ← matrix_map_action_mul_1 d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end differential_continuity_condition.ControlledDifferentialFactorization
