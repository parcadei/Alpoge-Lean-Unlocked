import P.DisjointAverageNormDistBounds_M20993
import P.ExistsBoundedCounterexampleCondition_M30275
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
open ComplexOperatorData
namespace LocalCoordinates
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : ComplexOperatorData S} {P₀ : ComplexOperatorData S₀}

theorem index_mem (P : ComplexOperatorData S) : P.N ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (.inl rfl)

theorem uniform_bound_of_projective_generators (h : P.CommutingLefschetzData) (u a z c : Completion S) (h1 : TwoPointTestFunction P.d u a) (h2 : TwoPointTestFunction P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => ske_100 P.σ P.d h.d_skew_adjoint p.1 p.2 q.1 q.2

theorem operator_relations_of_anticommutation {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.ContinuousOperatorIsomorphism P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪compare_local_sections e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (compare_local_sections e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem norm_compare_local_sections_le (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖compare_local_sections e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem transport_operator_add (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : compare_local_sections e e' (y + y') = compare_local_sections e e' y + compare_local_sections e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem tendsto_of_flat_valuation_transfer (coordinate_evaluation_condition : continuous_matrix_condition_1) (scaled_det_eq_of_mem_span : matrix_continuity_condition_1) (h : P.commuting_lefschetz_and_bounded_operators) {r : ℕ} {b : Fin r → Completion S} (f : P.IntegralDifferentialBasis b) :
    completion_tuple b P.T = completion_tuple b P.N + I • (completion_tuple b P.L - completion_tuple b P.Λ) ∧ star (completion_tuple b P.T) = completion_tuple b P.T ∧ completion_tuple b P.σ = (completion_tuple b P.σ)ᴴ ∧ completion_tuple b P.σ * completion_tuple b P.σ = 1 ∧
    Commute (completion_tuple b P.N) (completion_tuple b P.L - completion_tuple b P.Λ) ∧ (∀ y c, DifferentialHeightData P.N y c → completion_tuple b P.N * completion_tuple b y - completion_tuple b y * completion_tuple b P.N = c • completion_tuple b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → completion_tuple b y' = completion_tuple b P.σ * (completion_tuple b y)ᴴ * completion_tuple b P.σ) ∧
    ∃ y ∈ P.hypersurface_bound_of_jacobian, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, -⟩ := scaled_det_eq_of_mem_span S P h r b f
  obtain ⟨-, -, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := coordinate_evaluation_condition S P h.1
  have e : completion_tuple b P.T = completion_tuple b P.N + I • (completion_tuple b P.L - completion_tuple b P.Λ) := by rw [ComplexOperatorData.T, map_add, map_smul, map_sub]
  have is_semisimple_ad_of_commuting : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) mul_106
  have s2 : completion_tuple b P.σ * completion_tuple b P.σ = 1 := by rw [← ((dot_product_singleton_words _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 P.σ).1, mul_106, m1]
  have cm : ∀ y, Commute P.N y → Commute (completion_tuple b P.N) (completion_tuple b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((dot_product_singleton_words _ (index_mem P)).1 y).1, ← ((dot_product_singleton_words _ (index_mem P)).1 y).2, c.eq]
  refine ⟨e, ?_, ad_cube_apply_eq_ad_apply _ _ shifted_commutator_sandwich_eq_zero, s2, (cm _ h.1.operators_commute).sub_right (cm _ h.1.commute_generators), fun y c w => ?_, fun y y' a => affine_relation_arithmetic_action s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem ad_mul_vec_eq_inclusion_mul_ad_mul_projection (index_mem P)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun u w => ?_⟩
  · rw [e]
    exact norm_pairing_le_of_orthogonal (ad_cube_apply_eq_ad_apply _ _ h.1.normal_split_quotient) (ad_cube_apply_eq_ad_apply _ _ h.1.lattice_split_quotient)
  · rw [← ((dot_product_singleton_words _ (index_mem P)).1 y).1, ← ((dot_product_singleton_words _ (index_mem P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((dot_product_singleton_words _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 y').1, ← ((dot_product_singleton_words _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 (P.σ * y')).2]
    refine ad_cube_apply_eq_ad_apply _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [is_semisimple_ad_of_commuting] at q
    exact q
  · have bracket_quadratic_form_le : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := shifted_commutator_sandwich_eq_zero _ _
    have definable_formula_exists_arrays : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.normal_split_quotient _ _
    have eva_104 : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := shifted_commutator_sandwich_eq_zero _ _
    rw [is_semisimple_ad_of_commuting] at bracket_quadratic_form_le
    exact bracket_quadratic_form_le.trans (definable_formula_exists_arrays.trans eva_104)
end LocalCoordinates
open LocalCoordinates

theorem finite_matrix_condition_of_continuity : height_data_analytic_differential_condition → continuous_matrix_condition_1 → matrix_continuity_condition_1 → matrix_family_continuity_condition → continuous_on_rep_coordinates → flat_graded_frame_of_operator_bounds := by
  intro pl coordinate_evaluation_condition scaled_det_eq_of_mem_span tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb pair_eq_code_of_equality θ hθ norm_sq_mul_pow_le_sum_of_squares
  have A := fun t (h : t ∈ O) => tendsto_of_flat_valuation_transfer coordinate_evaluation_condition scaled_det_eq_of_mem_span (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (scaled_det_eq_of_mem_span (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.matrix_continuity_2 (F.iso t h) (fb t h) pair_eq_code_of_equality).2
  have dot_product_ad_eq := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb pair_eq_code_of_equality
  have hM : ∀ t ∈ O, operator_matrix_linear_map b₀ (b t) (e t) * (completion_tuple (b t) (P t).L - completion_tuple (b t) (P t).Λ) * operator_matrix_linear_map (b t) b₀ (e' t) = completion_tuple b₀ P₀.L - completion_tuple b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (operator_matrix_linear_map b₀ (b t) (e t) * completion_tuple (b t) (P t).N * operator_matrix_linear_map (b t) b₀ (e' t) - operator_matrix_linear_map b₀ (b s) (e s) * completion_tuple (b s) (P s).N * operator_matrix_linear_map (b s) b₀ (e' s) -
      (2 : ℂ) • (operator_matrix_linear_map b₀ (b s) (e s) * (θ s (t - s) + completion_tuple (b s) (P s).σ * (θ s (t - s))ᴴ * completion_tuple (b s) (P s).σ) * operator_matrix_linear_map (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := norm_sq_mul_pow_le_sum_of_squares s h
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine little_o_of_matrix_mul (tendsto_of_flat_valuation_transfer coordinate_evaluation_condition scaled_det_eq_of_mem_span F.matrix_continuity_2 pair_eq_code_of_equality).2.2.2.1 fun i j => (exists_quartic_duplication_matrix s P₀.σ (fun t => compare_local_sections (e t) (e' t) (P t).N) (fun v => compare_local_sections (e s) (e' s) (x s v))
      (fun v => compare_local_sections (e s) (e' s) (x' s v)) (fun v => compare_local_sections (e s) (e' s) (x s v + x' s v)) (fun v => transport_operator_add _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((dot_product_ad_eq j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => norm_compare_local_sections_le _ _ (hC v))
      fun v => operator_relations_of_anticommutation (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (ope_100 P₀.σ.completion (uniform_bound_of_projective_generators F.matrix_continuity_2.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (index_mem _))).1
    have e2 := (ope_100 P₀.σ.completion (uniform_bound_of_projective_generators F.matrix_continuity_2.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ mixed_anticommutator_eq_scaled_delta)).2
    rw [inner_completion_adjoint_1 (operator_relations_of_anticommutation (F.iso s h) y2), inner_completion_adjoint_1 (operator_relations_of_anticommutation (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, coeff_mul_sub_extremes_mem, coeff_mul_sub_extremes_mem, coeff_mul_sub_extremes_mem, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, DifferentialHeightData (completion_tuple (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := matrix_entry_criterion (θ s) (M := completion_tuple (b s) (P s).L - completion_tuple (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (valuation_matrix_approximation (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact valuation_matrix_approximation (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (operator_matrix_linear_map (b t) b₀ (e' t)) * exists_combined_theta_data P₀.n (completion_tuple (b t) (P t).T) * operator_matrix_linear_map (b t) b₀ (e' t) = completion_tuple b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (completion_tuple (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [exi_106 (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, weighted_monomial_mem (hM t ht), weighted_monomial_mem (hM s h), add_sub_add_right_eq_sub]

end ProjectiveVarieties_1.centralizes_rational_vector
