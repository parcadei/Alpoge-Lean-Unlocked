import P.ExistsUniformAdjointResidualBound_M70619
import P.HomIntertwinesAd_M13423
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
variable {D D' E : IsHypersurfacePresentation} {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {U : RootCorootAxioms D.n}

theorem real_extension_intertwines_ad (h : rectangular_matrix_condition D D' α) (x : complex_coordinate_condition D.n ℝ) : exists_positive_trace_ratio α * ad D.L ℝ x = ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ x) * exists_positive_trace_ratio α := by
  induction (mem_derivation_residue_set_top : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, h, matrix_transform_mul_1]
  | zero => simp [ad_zero_2]
  | add x z _ _ a b => rw [mulVec_add, ad_add_3, ad_add_3, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, a]
theorem map_ad_mul_vec_1 (h : rectangular_matrix_condition D D' α) (x x' : complex_coordinate_condition D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem ad_intertwines_coordinate_map (h : rectangular_matrix_condition D D' α) (y : complex_coordinate_condition D.n ℝ) (x : complex_coordinate_condition D.n ℚ) :
    ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ y) *ᵥ cartier_operator_of_perfect_field (α *ᵥ x) = exists_positive_trace_ratio α *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x := by
  rw [← lifted_matrix_mul_vec, mulVec_mulVec, ← real_extension_intertwines_ad h, mulVec_mulVec]
theorem centralizes_map (h : rectangular_matrix_condition D D' α) {y : complex_coordinate_condition D.n ℝ} {x : complex_coordinate_condition D.n ℚ} (a : centralizes_rational_vector D y x) : centralizes_rational_vector D' (exists_positive_trace_ratio α *ᵥ y) (α *ᵥ x) := by
  rw [centralizes_rational_vector, ad_intertwines_coordinate_map h, show _ *ᵥ cartier_operator_of_perfect_field x = 0 from a, mulVec_zero]
theorem height_prod_le_add {β : InvolutionPreservingRepresentation E.n D'.n ℚ} (h : rectangular_matrix_condition D D' α) (h' : rectangular_matrix_condition D' E β) : rectangular_matrix_condition D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem matrix_condition_inverse_2 {β : InvolutionPreservingRepresentation D.n D'.n ℚ} (h : rectangular_matrix_condition D D' α) (i : α * β = 1) (i' : β * α = 1) : rectangular_matrix_condition D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem closure_stable_under_linear_image (h : rectangular_matrix_condition D D' α) (d : D.aev_100 U = U) : D'.aev_100 (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [IsHypersurfacePresentation.aev_100, IsHypersurfacePresentation.aev_100, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, map_ad_mul_vec_1 h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, map_ad_mul_vec_1 h x x'⟩
theorem exists_inverse_with_denominator_1 {n n' : ℕ} {β : InvolutionPreservingRepresentation n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : InvolutionPreservingRepresentation n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : CompatibleLevelSystem D} {T' : CompatibleLevelSystem D'} {σ : ℂ ≃+* ℂ} {y y' : complex_coordinate_condition D.n ℝ} {y'' : complex_coordinate_condition D'.n ℝ} {u : ℕ → transform_compatible D.n ℤ} {v : ℕ → transform_compatible D'.n ℤ}
theorem projective_chart_of_centralizes (m : T.GaloisLevelCompatibility σ y y' u) {a : complex_coordinate_condition D.n ℚ} (h : ∀ x ∈ D.X, centralizes_rational_vector D x a) : ProjectiveBoxChart u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_pair a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show cartier_operator_of_perfect_field ((d : ℚ) • a) = (d : ℝ) • cartier_operator_of_perfect_field a from funext fun i => by simp [cartier_operator_of_perfect_field], mulVec_smul, show _ *ᵥ cartier_operator_of_perfect_field a = 0 from h x s,
    smul_zero]
theorem exists_quartic_duplication_matrix (m0 : integer_exponent_data) (conjugate_witt_matrix_relation : analytic_compatibility_2) (hx : analytic_polynomial_bound_condition_1) (transfer_invariant_valuation_predicate : analytic_polynomial_hypothesis_4) (pa : Pair T T') (h : D.Hom D' α) (m : T.GaloisLevelCompatibility σ y y' u)
    (m' : T'.GaloisLevelCompatibility σ (exists_positive_trace_ratio α *ᵥ y) y'' v) (c : IsCompl U (D.exists_common_valuation_denominator U)) (c' : ∀ a, a ∈ D.exists_common_valuation_denominator U ↔ ∀ x ∈ D.X, centralizes_rational_vector D x a)
    (t : ∀ y ∈ D.X, D.ultrafilter_bounded U y ∧ y ∈ derivation_residue_set U ∧ ∀ V, D.ultrafilter_bounded V y → V ≤ U) (s : ∀ a ∈ D.exists_common_valuation_denominator U, ∃ b, ProjectiveBoxChart v (α *ᵥ a) b) :
    ∃ β, rectangular_matrix_condition D D' β ∧ β.rank = α.rank ∧ ScaledFiltrationCompatibility u v α β ∧ FinitePrefixPermutation u U U ∧ (∀ x ∈ U, centralizes_rational_vector D' (y'' - exists_positive_trace_ratio β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = exists_positive_trace_ratio β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.conjugate_orbit_condition σ u N x x' ∧ T'.conjugate_orbit_condition σ v N (exists_positive_trace_ratio α *ᵥ x) (exists_positive_trace_ratio β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := transfer_invariant_valuation_predicate D D' T T' σ U α y y' u (exists_positive_trace_ratio α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => map_ad_mul_vec_1 h.1 x x', ad_intertwines_coordinate_map h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((conjugate_witt_matrix_relation D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨projective_chart_of_centralizes m ((c' a).1 p), s a p⟩
  obtain ⟨rk, lie_hom_of_commutator⟩ := (conjugate_witt_matrix_relation D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ derivation_residue_set U', exists_positive_trace_ratio β *ᵥ x = exists_positive_trace_ratio β₁ *ᵥ x := (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio β).mulVecLin (exists_positive_trace_ratio β₁).mulVecLin)).2
    fun x p => show exists_positive_trace_ratio β *ᵥ cartier_operator_of_perfect_field x = exists_positive_trace_ratio β₁ *ᵥ cartier_operator_of_perfect_field x by rw [lifted_matrix_mul_vec, lifted_matrix_mul_vec, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, lie_hom_of_commutator h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [centralizes_rational_vector, ad_sub_1, sub_mulVec, ad_intertwines_coordinate_map (lie_hom_of_commutator h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U' y', y'' + exists_positive_trace_ratio β *ᵥ (x - y') = exists_positive_trace_ratio β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨lie_hom_of_commutator h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end finite_scale_index.fib_100.int_102
