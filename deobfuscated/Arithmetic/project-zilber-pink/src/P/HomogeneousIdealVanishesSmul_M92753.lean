import Mathlib
import P.LocalConjugateCompatibility_M08550
import P.MatrixMulEntryMem_M87534
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem over_rename_of_injective {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {f : σ → τ}
    (hf : Function.Injective f) : Over K (MvPolynomial.rename f P) := fun d => by
  by_cases h0 : (MvPolynomial.rename f P).coeff d = 0
  · rw [h0]; exact K.zero_mem
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P d h0
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact h u

theorem eval_mem_of_sup_inf_closed {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {w : σ → ℂ} (hw : ∀ i, w i ∈ K) :
    MvPolynomial.eval w P ∈ K := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (h d) (prod_mem fun i _ => pow_mem (hw i) _)

theorem is_algebraic_of_subalgebra_inclusion {K K' : Subfield ℂ} (h : K ≤ K') {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic K' t := by
  obtain ⟨p, hp, h0⟩ := ht
  exact ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩

theorem root_eq_zero_or_mem {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Polynomial ℂ} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ K)
    {t : ℂ} (ht : p.eval t = 0) : t ∈ K := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap K ℂ) p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have hi : IsIntegral K t := IsAlgebraic.isIntegral
    ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at ht⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact y.2

theorem dense_of_algebraically_closed {K : Subfield ℂ} (hK : IsAlgClosed K) : Dense (K : Set ℂ) := by
  have hI : I ∈ K := root_eq_zero_or_mem hK (p := Polynomial.X ^ 2 + Polynomial.C 1) (Polynomial.X_pow_add_C_ne_zero two_pos 1)
    (fun n => by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      exact add_mem (by split_ifs <;> simp) (by split_ifs <;> simp)) (by simp)
  refine Metric.dense_iff.2 fun z ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨p + q * I, ?_, add_mem (SubfieldClass.ratCast_mem K p) (mul_mem (SubfieldClass.ratCast_mem K q) hI)⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_self, add_zero,
    sub_im, add_im, mul_im, zero_add]
  linarith

theorem homogeneous_ideal_vanishes_smul {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem deriv_sym_line {G : ℕ} {ψ : invariant_forms_submodule G → ℂ} {v : invariant_forms_submodule G} (h : DifferentiableAt ℂ ψ v) (Δ : WittCoordinateLift G) :
    deriv (fun t : ℂ => ψ (scalar_tower_polynomial_comparison (sym v + t • Δ))) 0 = fderiv ℂ ψ v (scalar_tower_polynomial_comparison Δ) := by
  have h1 : ∀ t : ℂ, scalar_tower_polynomial_comparison (sym v + t • Δ) = v + t • scalar_tower_polynomial_comparison Δ := fun t => by
    conv_rhs => rw [← comparison_sym v]
    rfl
  have h2 : HasDerivAt (fun t : ℂ => v + t • scalar_tower_polynomial_comparison Δ) (scalar_tower_polynomial_comparison Δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (scalar_tower_polynomial_comparison Δ)).const_add v
  simp only [h1]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).deriv

theorem directional_log_deriv_eq {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    (a t : d → ℂ) : ∑ i, t i • exists_integral_adjoint_separator c i a = matrix_directional_derivative ℂ c a t * (c a)⁻¹ := by
  conv_rhs => rw [pi_eq_sum_univ' t, directional_derivative_sum_smul, Finset.sum_mul]
  simp only [exists_integral_adjoint_separator, Matrix.smul_mul]

theorem analytic_matrix_of_det_ne_zero {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ}
    {D : Set (d → ℂ)} {a : d → ℂ} (hD : IsOpen D) (ha : a ∈ D) (hc : matrix_analytic_on ℂ c D) {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (h1 : LieGeneratingWeights c a) (h2 : is_matrix_lie_algebra (Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)))
    (h3 : ∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)) :
    (∀ i, exists_integral_adjoint_separator (fun w => A * c w) i a = A * exists_integral_adjoint_separator c i a * A⁻¹) ∧ LieGeneratingWeights (fun w => A * c w) a ∧
      is_matrix_lie_algebra (Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator (fun w => A * c w) i a)) ∧
      ∀ w ∈ D, ∀ j, exists_integral_adjoint_separator (fun w => A * c w) j w ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator (fun w => A * c w) i a) := by
  have e : ∀ w ∈ D, ∀ i, exists_integral_adjoint_separator (fun w => A * c w) i w = A * exists_integral_adjoint_separator c i w * A⁻¹ := fun w hw i => by
    simp only [exists_integral_adjoint_separator, matrix_directional_derivative_const_mul A fun i j => hc i j w hw, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ A⁻¹ ∘ₗ LinearMap.mulLeft ℂ A
  have hs : Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator (fun w => A * c w) i a) =
      (Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)).map φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [e a ha]
    rfl
  refine ⟨e a ha, fun ψ p1 p2 projection_eq_of_bracket_eq_zero => h1 ψ p1 p2 ?_, ?_, fun w hw j => ?_⟩
  · filter_upwards [projection_eq_of_bracket_eq_zero, hD.mem_nhds ha] with w hw h_mem_1693 z hz
    exact hw z (by rw [matrix_directional_derivative_const_mul A fun i j => hc i j w h_mem_1693, hz, Matrix.mul_zero])
  · rw [hs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨_, h2 x hx y hy, ?_⟩
    show A * (x * y - y * x) * A⁻¹ = A * x * A⁻¹ * (A * y * A⁻¹) - A * y * A⁻¹ * (A * x * A⁻¹)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left A _ hA.isUnit]
  · rw [hs, e w hw]
    exact ⟨_, h3 w hw j, rfl⟩

theorem normalized_coordinate_dimension_le {κ : Type} [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ) (c₀ : κ) :
    complex_coordinate_degree_over_subfield K (fun k => x k / x c₀) ≤ exi_111 K x :=
  csSup_le_csSup' ⟨Fintype.card κ, by
    rintro n ⟨c, j, h⟩
    simpa using Fintype.card_le_of_injective j
      (Function.Injective.of_comp (f := fun k => x k / x c) h.injective)⟩ fun n ⟨j, h⟩ => ⟨c₀, j, h⟩

theorem exists_countable_subfield_containing (s : Set ℂ) (hs : s.Countable) : ∃ k : Subfield ℂ, Countable k ∧ F.Alg_100 ≤ k ∧ s ⊆ k := by
  have h1 : ((F.Alg_100 : Set ℂ) ∪ s).Countable := ((Algebraic.countable ℚ ℂ).mono fun x hx =>
    mem_algebraicClosure_iff.1 hx).union hs
  refine ⟨Subfield.closure (F.Alg_100 ∪ s), Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 h1) le_rfl)), fun x hx => Subfield.subset_closure (Or.inl hx),
    fun x hx => Subfield.subset_closure (Or.inr hx)⟩

theorem analytic_continuity_of_finite_data (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (analytic_map_condition_holds : matrix_translation_half_bound) (h_arg_9854 : analytic_continuity_condition_1) (h_arg_10100 : analytic_continuity_condition_11) (h_arg_5111 : annihilator_analytic_extension_condition) (h_arg_4394 : annihilator_continuity_condition) (germ : analytic_continuity_condition_56)
    (least : complex_analytic_condition) {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (conjugate_point_condition (g + r) d e)} {Γ Λ : Subgroup (GermExpressionBound (g + r))} {𝔩 𝔮 : Lie (g + r)} {𝔫 : Lie g} (hM : ConnectedInvariantPrincipalOpen h S Γ)
    (hn : LieSubspaceCompatibility ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫) (hΛ : ∀ γ ∈ Λ, laurent_series_compatible γ) {D : Set (d → ℂ)} {a : d → ℂ}
    {σ : (d → ℂ) → EquivariantFiltrationFamily (g + r) e} (hD : IsOpen D) (hc : Convex ℝ D) (ha : a ∈ D) (hσ : AnalyticOnNhd ℂ σ D)
    (hS : ∀ w ∈ D, (w, σ w) ∈ S) {T₁ : WittCoordinateLift (g + r)} (hq : is_admissible_matrix.SmallRangeSequence 𝔮 T₁)
    (combine_arithmetic_bounds : ∀ w ∈ D, sym (σ w).1 ∈ mem_of_iterate_smul_relation Λ (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔮 T₁)) :
    ∃ γ ∈ Λ, ∃ h_arg_8307, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_8307 ∧ h_arg_8307 ≤ 𝔮 ∧ is_admissible_matrix.SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 (sym (σ a).1)) := by
  have hpq : ∀ γ ∈ Λ, map_matrix_projector_formulas (exists_derivation_over_algebraic_extension γ.1) := fun γ hγ => ((analytic_map_condition_holds g r).2.2.1 γ (hΛ γ hγ)).1
  have hact : ∀ γ : GermExpressionBound (g + r), arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := fun γ => funext ((exists_square_decomposition_of_quartic _).1 γ.1)
  have trace_bound_of_entry_bounds : ∀ γ ∈ Λ, ∃ h_arg_4013, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔮 h_arg_4013 ∧ is_admissible_matrix.lie_subspace_compatible h_arg_4013 (arithmeticAction_1 γ.1 T₁) ∧ is_admissible_matrix.SmallRangeSequence h_arg_4013 (arithmeticAction_1 γ.1 T₁) ∧
      arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔮 T₁ = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_4013 (arithmeticAction_1 γ.1 T₁) := fun γ hγ => by
    obtain ⟨h_arg_4013, hC⟩ := (lie_compatible_arithmetic_action _ _ (hpq γ hγ).1).1 𝔮
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := ((h_arg_10100 g r _ (hpq γ hγ)).2.2.2 _ _ hC).2.2 _ hq.1
    rw [hact]
    exact ⟨h_arg_4013, hC, shifted_commutator_sandwich_eq_zero (((h_arg_9854 g r).2.2 _ hq.1).2.2.1 _ hq).1, mul_106 hq, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  have : Countable (upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hX⟩ := h_arg_4394 g r d D (fun w => sym (σ w).1)
    ((fun γ : GermExpressionBound (g + r) => arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔮 T₁) '' Λ) hD ⟨⟨a, ha⟩, hc.isPreconnected⟩
    (fun i j w hw => analytic_at_sym_entry (analyticAt_fst.comp (hσ w hw)) i j) ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨h_arg_4013, -, shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := trace_bound_of_entry_bounds γ hγ
      exact ⟨h_arg_4013, _, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hM.mem _ (hS w hw)) ⟨a, ha, by
      filter_upwards [hD.mem_nhds ha] with w hw
      obtain ⟨γ, hγ, T', hT', h1⟩ := combine_arithmetic_bounds w hw
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', hT', h1.symm⟩⟩
  obtain ⟨h_arg_4013, hC, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := trace_bound_of_entry_bounds γ hγ
  beta_reduce at hX
  rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at hX
  have h1 := (germ g r h_arg_4013 _).1 d e h S Γ hM ⟨a, σ, (hσ a ha).continuousAt,
    Filter.mem_of_superset (hD.mem_nhds ha) fun w hw => ⟨hS w hw, hX ⟨w, hw, rfl⟩⟩⟩
  have hT := hX ⟨a, ha, rfl⟩
  have h2 := least g r _ Γ 𝔩 𝔫 hn _ ⟨_, hS a ha, rfl⟩ h_arg_4013 (by
    rw [((h_arg_5111 g r _ _ shifted_commutator_sandwich_eq_zero).2.1 _ hT).2.1]
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq)
  have hγ' := Λ.inv_mem hγ
  obtain ⟨h_arg_8307, hC'⟩ := (lie_compatible_arithmetic_action _ _ (hpq _ hγ').1).1 𝔩
  have hk : ∀ (δ : GermExpressionBound (g + r)) A, exists_derivation_over_algebraic_extension δ.1 * (exists_derivation_over_algebraic_extension δ⁻¹.1 * A * (exists_derivation_over_algebraic_extension δ⁻¹.1)⁻¹) * (exists_derivation_over_algebraic_extension δ.1)⁻¹ = A := fun δ A => by
    rw [inverse_matrix_mul_self, inverse_matrix_mul_self, inv_inv]
    simp only [← Matrix.mul_assoc, representation_mul_inv_1, Matrix.one_mul]
    rw [Matrix.mul_assoc, representation_mul_inv_1, Matrix.mul_one]
  refine ⟨γ⁻¹, hγ', h_arg_8307, hC', fun A hA => (hC A).2 (h2 ((hC' _).2 ?_)), ?_⟩
  · have := hk γ⁻¹ A
    rw [inv_inv] at this
    rwa [this]
  · rw [hact]
    refine (((h_arg_10100 g r _ (hpq _ hγ')).2.2.2 h_arg_4013 𝔮 fun A => by rw [hC, hk]).2.2 _ hT.1).2.1 ⟨hT.1, mul_106.2.1, ?_⟩
    simpa using Submodule.add_mem _ hT.2 mul_106.2.2

end is_admissible_matrix.holds_for_admissible_forms
