import P.ExistsBoundedAnnihilatorOfAeval_M58032

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.polynomial_continuity_condition_17
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def ev (T : WittCoordinateLift G) : upper_half_plane_relation G ℂ →ₗ[ℂ] WittCoordinateLift G where
  toFun A := derivation_to_triples T * A * stacked_period_matrix T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem evaluation_eq_map (𝔩 : Lie G) (T : WittCoordinateLift G) : eval_eq_sum_of_degree_cover 𝔩 T = (exists_uniform_bound_of_small_sq_integral 𝔩).map (ev T) := by
  rw [exists_uniform_bound_of_small_sq_integral, Submodule.map_span, Set.image_image]; rfl

theorem mem_cell_iff_scaled_bounds {𝔩 : Lie G} {A : upper_half_plane_relation G ℚ} (h : A ∈ 𝔩) : toC A ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem commutator_mem_span {𝔩 : Lie G} {U : Submodule ℂ (upper_half_plane_relation G ℂ)} {X : upper_half_plane_relation G ℂ} (h : ∀ A ∈ 𝔩, X * toC A - toC A * X ∈ U)
    {Y : upper_half_plane_relation G ℂ} (hY : Y ∈ exists_uniform_bound_of_small_sq_integral 𝔩) : X * Y - Y * X ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X))).2
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) hY

theorem commutator_mem_complex_span_1 {𝔩 : Lie G} {A : upper_half_plane_relation G ℚ} (hA : A ∈ 𝔩) {Y : upper_half_plane_relation G ℂ} (hY : Y ∈ exists_uniform_bound_of_small_sq_integral 𝔩) :
    toC A * Y - Y * toC A ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := commutator_mem_span (fun B hB => by
  have e : toC (A * B - B * A) = toC A * toC B - toC B * toC A := by ext i j; simp [toC, mul_apply]
  exact e ▸ mem_cell_iff_scaled_bounds (𝔩.lie_mem hA hB)) hY

theorem mem_of_complexification_mem {𝔩 : Lie G} {A : upper_half_plane_relation G ℚ} (h : toC A ∈ exists_uniform_bound_of_small_sq_integral 𝔩) : A ∈ 𝔩 := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have e : ∀ (z : ℂ) (B : upper_half_plane_relation G ℚ), (z • toC B).map f = f z • B := fun z B => by
    ext i j
    show f (z * (B i j : ℂ)) = f z * B i j
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ Y ∈ exists_uniform_bound_of_small_sq_integral 𝔩, ∀ z : ℂ, (z • Y).map f ∈ 𝔩 := fun Y hY => by
    induction hY using Submodule.span_induction with
    | mem _ h => obtain ⟨B, hB, rfl⟩ := h; exact fun z => e z B ▸ 𝔩.smul_mem _ hB
    | zero => exact fun z => by rw [smul_zero, Matrix.map_zero _ (map_zero f)]; exact zero_mem _
    | add _ _ _ _ h1 h2 => exact fun z => by rw [smul_add, Matrix.map_add _ (map_add f)]; exact add_mem (h1 z) (h2 z)
    | smul a _ _ h1 => exact fun z => by rw [smul_smul]; exact h1 _
  have := key _ h 1
  rwa [e, show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, one_smul] at this

def thi_100 (X A : upper_half_plane_relation G ℂ) : upper_half_plane_relation G ℂ :=
  I • (X * A - A * X) - (2 : ℂ)⁻¹ • (X * (X * A - A * X) - (X * A - A * X) * X)

theorem lie_action_mem {𝔩 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (h : lie_subspace_compatible 𝔩 T) {Y : upper_half_plane_relation (g + r) ℂ} (hY : Y ∈ exists_uniform_bound_of_small_sq_integral 𝔩) :
    thi_100 (transfer_invariant_valuation_predicate T) Y ∈ exists_uniform_bound_of_small_sq_integral 𝔩 :=
  sub_mem (Submodule.smul_mem _ _ (commutator_mem_span h.2.2 hY)) (Submodule.smul_mem _ _ (commutator_mem_span h.2.2 (commutator_mem_span h.2.2 hY)))

theorem valuation_comparison_of_linear_forms {T : WittCoordinateLift G} {Q : Matrix (power_series_order_ideal G) (Fin G) ℂ} (h : (fromCols (stacked_period_matrix T) Q).det ≠ 0) {X : upper_half_plane_relation G ℂ}
    (hX : X = fromCols (stacked_period_matrix T) Q * fromBlocks (I • 1) 0 0 (-I • 1) * (fromCols (stacked_period_matrix T) Q)⁻¹) :
    ∃ (U : Matrix (power_series_order_ideal G) (Fin G) ℂ) (V : Matrix (Fin G) (power_series_order_ideal G) ℂ), derivation_to_triples T * U = 1 ∧ V * stacked_period_matrix T = 1 ∧
      ∀ A, thi_100 X A = (4 : ℂ) • (U * ev T A * V) := by
  have h1 := mul_nonsing_inv _ h.isUnit
  have h2 := nonsing_inv_mul _ h.isUnit
  rw [← fromRows_toRows (fromCols (stacked_period_matrix T) Q)⁻¹] at h1 h2 hX
  generalize (fromCols (stacked_period_matrix T) Q)⁻¹.toRows₁ = V, (fromCols (stacked_period_matrix T) Q)⁻¹.toRows₂ = W at h1 h2 hX
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at h2
  rw [fromCols_mul_fromBlocks] at hX
  rw [fromCols_mul_fromRows] at h1 hX
  have h0 : derivation_to_triples T * stacked_period_matrix T = 0 := by simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]
  have h3 : derivation_to_triples T * Q * W = derivation_to_triples T := by
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, h0] using congrArg (derivation_to_triples T * ·) h1
  obtain ⟨Z, h4⟩ : ∃ Z : WittCoordinateLift G, derivation_to_triples T * Q * Z = 1 := ⟨W * fromRows (1 : WittCoordinateLift G) (0 : WittCoordinateLift G), by
    rw [← Matrix.mul_assoc, h3]; simp [derivation_to_triples, fromCols_mul_fromRows]⟩
  have h5 : Z * derivation_to_triples T = W := by
    rw [← h3, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul]
  refine ⟨Q * Z, V, by rw [← Matrix.mul_assoc, h4], h2.1, fun A => ?_⟩
  have abv_100 : Q * Z * ev T A * V = Q * W * A * (stacked_period_matrix T * V) := by
    rw [← h5]
    show _ * (derivation_to_triples T * A * stacked_period_matrix T) * _ = _
    simp only [Matrix.mul_assoc]
  have h7 : stacked_period_matrix T * V * (stacked_period_matrix T * V) = stacked_period_matrix T * V := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h2.1, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at hX
  rw [abv_100]
  rw [eq_sub_of_add_eq' h1] at hX ⊢
  generalize stacked_period_matrix T * V = P at hX h7 ⊢
  have h_loc_9582 : ∀ B, P * (P * B) = P * B := fun B => by rw [← mul_assoc, h7]
  simp only [thi_100, hX, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, h7, h_loc_9582]
  match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

theorem block_matrix_identity_1 (R : Type) [Field R] (S : IteratedIdealBounds r R) : bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, spe_100]

theorem common_denominator_eq_smul (c : ℂ) (a : upper_half_plane_relation g ℂ) (v : is_projective_tensor_power g r ℂ) (s S : IteratedIdealBounds r ℂ) :
    bounded_aeval_of_common_denominator c a v s * bounded_aeval_of_common_denominator 0 0 0 S = -c • bounded_aeval_of_common_denominator 0 0 0 S ∧ bounded_aeval_of_common_denominator 0 0 0 S * bounded_aeval_of_common_denominator c a v s = c • bounded_aeval_of_common_denominator 0 0 0 S := by
  simp only [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_mul_equiv]
  constructor <;> ext i j <;> obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;>
    obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
    simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]

theorem continuous_at_of_det_ne_zero {T : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) : ContinuousAt transfer_invariant_valuation_predicate T := by
  have h0 : ∀ a b, Continuous fun T : WittCoordinateLift (g + r) => stacked_period_matrix T a b := by
    rintro (a | a) b
    exacts [continuous_id.matrix_elem a b, continuous_const]
  have h1 : Continuous (exists_homogeneous_of_bounded_polynomial : WittCoordinateLift (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact h0 a b
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) b <;> simp only [exists_homogeneous_of_bounded_polynomial, fromCols_apply_inr, of_apply,
        Fin.addCases_left, Fin.addCases_right]
      exacts [(h0 _ _).star, continuous_const]
  exact (h1.continuousAt.mul continuousAt_const).mul ((continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)).comp h1.continuousAt)

theorem analytic_extension_of_coordinate_bounds (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (number_field_eq : analytic_continuation_condition_40) : annihilator_analytic_extension_condition := by
  intro g r 𝔩 T h
  obtain ⟨D, Φ, Ξ, C⟩ := number_field_eq g r 𝔩 T h
  obtain ⟨U, V, hU, hV, hp⟩ := valuation_comparison_of_linear_forms (number_field_polynomial_data_2 g r T h.1).1 (X := transfer_invariant_valuation_predicate T) rfl
  refine ⟨⟨h.1, by simp⟩, fun T' h' => ⟨⟨h'.1, h.2.1, fun A hA => ?_⟩, Set.ext fun T'' => and_congr_right fun _ =>
    ⟨fun e => by simpa using add_mem e h'.2, fun e => by simpa using sub_mem e h'.2⟩, ?_⟩,
    fun T' h1 h2 => ⟨h1, ?_⟩, fun 𝔨 hk => ?_, fun S hS => mem_of_complexification_mem ?_⟩
  · convert sub_mem (h.2.2 A hA) (commutator_mem_complex_span_1 hA h'.2) using 1
    noncomm_ring
  · obtain ⟨w, hw, rfl⟩ := C.op.2.2.2.2.superset h'
    let f : (Fin (dyadic_quadratic_valuation_bound 𝔩 T) → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r) := (fderiv ℂ (fun w i j => Φ w i j) w).toLinearMap
    have e : eval_eq_sum_of_degree_cover 𝔩 (Φ w) = LinearMap.range f :=
      Submodule.ext fun Δ => ((C.tan w hw).2 Δ).trans (exists_congr fun _ => eq_comm)
    show Module.finrank ℂ (eval_eq_sum_of_degree_cover 𝔩 (Φ w)) = _
    rw [e, LinearMap.finrank_range_of_inj (f := f) (C.tan w hw).1, Module.finrank_fin_fun]
  · exact (exists_uniform_bound_of_small_sq_integral 𝔩).closed_of_finiteDimensional.closure_subset
      (((continuous_at_of_det_ne_zero (number_field_polynomial_data_2 g r T' h1).1).sub continuousAt_const).continuousWithinAt.mem_closure h2 fun _ e => e.2)
  · have e1 : exists_uniform_bound_of_small_sq_integral (𝔩 ⊓ 𝔨) = exists_uniform_bound_of_small_sq_integral 𝔩 ⊓ exists_uniform_bound_of_small_sq_integral 𝔨 := by rw [← sInf_pair, (core_condition_22 g r).1, iInf_pair]
    have e2 : eval_eq_sum_of_degree_cover (𝔩 ⊓ 𝔨) T = eval_eq_sum_of_degree_cover 𝔩 T ⊓ eval_eq_sum_of_degree_cover 𝔨    T := by
      simp only [evaluation_eq_map, e1]
      refine le_antisymm (Submodule.map_inf_le               _) ?_
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
      refine ⟨(4 : ℂ)⁻¹ • thi_100 (transfer_invariant_valuation_predicate T) a, Submodule.smul_mem _ _ ⟨lie_action_mem h ha, by rw [hp, ← e, ← hp]; exact lie_action_mem hk hb⟩, ?_⟩
      rw [hp, inv_smul_smul₀ (by norm_num : (4               : ℂ) ≠ 0)]
      show derivation_to_triples T * (_ : upper_half_plane_relation (g + r) ℂ) * stacked_period_matrix T   = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,            hU, Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨h.1, fun A hA => h.2.1 A hA.1, fun              A hA => e1.ge ⟨h.2.2 A hA.1, hk.2.2 A hA.2⟩⟩,
      Set.ext fun T' => ⟨fun a => ⟨⟨a.1, (e1.le              a.2).1⟩, a.1, (e1.le a.2).2⟩, fun a => ⟨a.1.1, e1.ge ⟨a.1.2, a.2.2⟩⟩⟩,
      e2, ?_, fun hn => ?_⟩
    · obtain ⟨W, a1, a2, -⟩ := C.sub 𝔨 hk
      rw [← a1, ← C.op.2.2.2.2]
      refine ⟨fun a => ?_, fun a => ?_⟩
      · rw [W.eq_top_of_nonempty_interior' ⟨0,               mem_interior.2 ⟨D, fun w hw => (a2 w hw).1 (a ⟨w, hw, rfl⟩), C.op.1,
          C.op.2.2.1⟩⟩, finrank_top, Module.finrank_fin_fun]
      · rintro _ ⟨w, hw, rfl⟩
        rw [a2 w hw, Submodule.eq_top_of_finrank_eq          (W.finrank_le.antisymm ((Module.finrank_fin_fun ℂ).trans_le a))]
        trivial
    · let 𝔪 : Lie (g + r) := { 𝔩.toSubmodule ⊔               𝔨.toSubmodule with
        lie_mem' := fun {x y} hx hy => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1  hx
          obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1  hy
          refine Submodule.mem_sup.2 ⟨_, add_mem             (add_mem (𝔩.lie_mem ha hc) ((𝔩.mem_normalizer_iff' d).1 (hn hd) a ha))
            ((𝔩.mem_normalizer_iff b).1 (hn hb)              c hc), _, 𝔨.lie_mem hb hd, ?_⟩
          rw [add_lie, lie_add, lie_add, add_assoc]          }
      have spe_100 : exists_uniform_bound_of_small_sq_integral (𝔩 ⊔ 𝔨) = exists_uniform_bound_of_small_sq_integral 𝔩 ⊔ exists_uniform_bound_of_small_sq_integral 𝔨 := by
        refine le_antisymm (Submodule.span_le.2              ?_) (sup_le (Submodule.span_mono (Set.image_mono
          (le_sup_left : 𝔩 ≤ 𝔩 ⊔ 𝔨))) (Submodule.span_mono   (Set.image_mono (le_sup_right : 𝔨 ≤ 𝔩 ⊔ 𝔨))))
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1    ((sup_le (fun _ => Submodule.mem_sup_left)
          (fun _ => Submodule.mem_sup_right) :               𝔩 ⊔ 𝔨 ≤ 𝔪) hA)
        exact Submodule.mem_sup.2 ⟨_, mem_cell_iff_scaled_bounds ha,            _, mem_cell_iff_scaled_bounds hb, by ext i j; simp [toC]⟩
      obtain ⟨𝔭, hP, -⟩ := (core_condition_22 g r).2.1
      refine ⟨⟨h.1, fun A hA => (hP A).1 ((sup_le            (fun B hB => (hP B).2 (h.2.1 B hB))
        (fun B hB => (hP B).2 (hk.2.1 B hB)) :               𝔩 ⊔ 𝔨 ≤ 𝔭) hA), fun A hA => ?_⟩, ?_⟩
      · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1      (spe_100.le (mem_cell_iff_scaled_bounds hA))
        exact spe_100.ge (Submodule.mem_sup.2 ⟨_, commutator_mem_span    h.2.2 ha, _, commutator_mem_span hk.2.2 hb, by rw [← e]; noncomm_ring⟩)
      · show Module.finrank ℂ (eval_eq_sum_of_degree_cover _ T) + Module.finrank ℂ (eval_eq_sum_of_degree_cover _ T) = _
        rw [e2, evaluation_eq_map, spe_100, Submodule.map_sup,         ← evaluation_eq_map, ← evaluation_eq_map]
        exact Submodule.finrank_sup_add_finrank_inf_eq       _ _
  · obtain ⟨a, ha, e⟩ := (evaluation_eq_map 𝔩 T).le hS
    have e1 : toC (bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℚ) S) = bounded_aeval_of_common_denominator 0 0 0 (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S)) := by
      rw [block_matrix_identity_1, block_matrix_identity_1]
      ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [toC, exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]
    have e2 : ev T (bounded_aeval_of_common_denominator 0 0 0 (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S))) = idempotent_glue_mul g (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S)) := by
      show derivation_to_triples T * (_ : upper_half_plane_relation (g + r) ℂ) * stacked_period_matrix T = _
      simp [block_matrix_identity_1, derivation_to_triples, stacked_period_matrix, idempotent_glue_mul, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    have spe_100 := Submodule.smul_mem _ (4 : ℂ)⁻¹ (lie_action_mem h ha)
    rw [hp, e, ← e2, ← hp, (number_field_polynomial_data_2 g r T h.1).2.2.1] at spe_100
    simp only [thi_100, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, common_denominator_eq_smul] at spe_100
    convert spe_100 using 1
    rw [e1]
    match_scalars
    ring_nf
    simp only [I_sq]
    ring

end is_admissible_matrix.polynomial_continuity_condition_17
