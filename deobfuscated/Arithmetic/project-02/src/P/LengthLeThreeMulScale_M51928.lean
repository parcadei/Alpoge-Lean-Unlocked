import P.ConfigurationMapNormalization_M19064

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_subring_local_section_condition

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {S : FiniteFieldFamily L}
  (X : Frame Ω F) (M : AnalyticLocalSection Ω F S)

def place_linear_form (hC : Bou_101) (y : Place_1 Ω F) (g : F) : F →ₗ[Ω] Ω where
  toFun q := X.exists_residue_specialization y (g * q)
  map_add' q q' := by
    rw [mul_add]
    exact (hC.field_algebra_condition_23 Ω F X y _ _ 0).1
  map_smul' c q := by
    rw [Algebra.smul_def, mul_left_comm, (hC.field_algebra_condition_23 Ω F X y _ 0 c).2]
    rfl

theorem residue_pairing_apply (hC : Bou_101) (y : Place_1 Ω F) (g q : F) : place_linear_form X hC y g q = X.exists_residue_specialization y (g * q) := rfl

omit [Algebra L Ω] [IsCurveFunctionField Ω F] in
theorem linear_form_bound_on_span {ρ : ℕ} (b : Valuation Ω ℝ≥0) (ν : F → ℝ≥0) {η : Fin ρ → F} {w : Fin ρ → Ω}
    (hon : valued_family_condition b ν fun j => (w j)⁻¹ • η j) (φ : F →ₗ[Ω] Ω) (hφ : ∀ k, b (φ (η k)) ≤ b (w k)) {q : F}
    (hq : q ∈ Submodule.span Ω (Set.range η)) : b (φ q) ≤ ν q := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hq
  have hw : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hon.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hon.map_zero_1] at h1
    exact zero_ne_one h1
  have e : ∑ k, a k • η k = ∑ k, (a k * w k) • (w k)⁻¹ • η k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw k), mul_one]
  have h := hon fun k => a k * w k
  simp only at h
  rw [e, h, ← e, map_sum]
  refine b.map_sum_le fun k _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  calc b (a k) * b (φ (η k)) ≤ b (a k) * b (w k) := mul_le_mul_of_nonneg_left (hφ k) zero_le
    _ = b (a k * w k) := (map_mul _ _ _).symm
    _ ≤ _ := Finset.le_sup (f := fun i => b (a i * w i)) (Finset.mem_univ k)

theorem length_le_three_mul_scale (hC : Bou_101) {b : Valuation Ω ℝ≥0} (hF : WittCoordinateRelations X b M) (hb2 : b 2 = 1) {β : S.monodromy_comparison_condition}
    (hβ : β ∈ S.filtration_data_of_injective_cast) {c : Ω} (hc : c ≠ 0) {y y' : Place_1 Ω F} (hy : M.Over y β) (hy' : M.Over y' β)
    (hres : ∀ y'' ∈ ({y, y'} : Set (Place_1 Ω F)), ∀ a, y''.finrank_le_sum_local_contributions 0 a →
      2 * c * X.exists_residue_specialization y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.adj_100 β)))) = y''.val a)
    (com_102 : ∀ a ∈ M.Pol_101 β, (∃ a' ∈ M.Pol_101 β, ∃ a'' ∈ M.Pol_101 β, a = M.par β * a' + M.par (S.adj_100 β) * a'') →
      b (y.val a + y'.val a) ≤ b c)
    {η : F} {exists_nonarchimedean_approximation δ : Ω} (hwk : exists_nonarchimedean_approximation ≠ 0) (hδ : δ = 0 ∨ exists_nonarchimedean_approximation = c ∧ δ = 1)
    (hη : ∃ a ∈ M.Pol_101 β, ∃ a' ∈ M.Pol_101 β, exists_nonarchimedean_approximation⁻¹ • η * M.gen X β ^ 2 - algebraMap Ω F δ =
      M.par β * a + M.par (S.adj_100 β) * a') :
    b (δ - (X.exists_residue_specialization y (comparison_scalar X M β * η) + X.exists_residue_specialization y' (comparison_scalar X M β * η))) ≤ b exists_nonarchimedean_approximation := by
  obtain ⟨a, ha, a', ha', he⟩ := hη
  have h_mem_1483 : M.par β * a + M.par (S.adj_100 β) * a' ∈ M.Pol_101 β := by
    have hp' : M.par (S.adj_100 β) ∈ M.Pol_101 β := by
      rw [← M.atlas_invariant_under_adjoint β]
      exact hF.parameter_mem_atlas _
    rw [← M.mem_of_valuation_tests hC β] at ha ha' hp' ⊢
    exact add_mem (mul_mem ((M.mem_of_valuation_tests hC β).2 (hF.parameter_mem_atlas β)) ha) (mul_mem hp' ha')
  have h2 : (2 : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hb2
    exact zero_ne_one hb2
  obtain ⟨-, hx, -, hxy⟩ := hF.node β hβ
  have hg0 := hF.exists_transcendence_basis_of_valuations β
  have h_loc_8659 : comparison_scalar X M β * η = algebraMap Ω F exists_nonarchimedean_approximation *
      (algebraMap Ω F δ * (1 / (M.gen X β * M.par β * (M.par β - M.par (S.adj_100 β)))) +
        (M.par β * a + M.par (S.adj_100 β) * a') / (M.gen X β * M.par β * (M.par β - M.par (S.adj_100 β)))) := by
    rw [← he, Algebra.smul_def, map_inv₀]
    unfold comparison_scalar
    have hw : algebraMap Ω F exists_nonarchimedean_approximation ≠ 0 := (map_ne_zero _).2 hwk
    field_simp
    ring
  have h_loc_14555 : ∀ y'' ∈ ({y, y'} : Set (Place_1 Ω F)), M.Over y'' β →
      2 * c * X.exists_residue_specialization y'' (comparison_scalar X M β * η) = exists_nonarchimedean_approximation * (δ + y''.val (M.par β * a + M.par (S.adj_100 β) * a')) := by
    intro y'' h_loc_10606 h_loc_8341
    have h1 := hres y'' h_loc_10606 1 (by simpa using y''.constant_regular_at_place hC.field_algebra_condition 1)
    have h3 := hres y'' h_loc_10606 _ (h_mem_1483.1 y'' h_loc_8341)
    rw [y''.val_100 hC] at h1
    rw [h_loc_8659, (hC.field_algebra_condition_23 Ω F X y'' _ 0 exists_nonarchimedean_approximation).2, (hC.field_algebra_condition_23 Ω F X y'' _ _ 0).1,
      (hC.field_algebra_condition_23 Ω F X y'' _ 0 δ).2]
    linear_combination exists_nonarchimedean_approximation * δ * h1 + exists_nonarchimedean_approximation * h3
  have hR := h_loc_14555 y (by simp) hy
  have hR' := h_loc_14555 y' (by simp) hy'
  have hμ := com_102 _ h_mem_1483 ⟨a, ha, a', ha', rfl⟩
  have e1 : X.exists_residue_specialization y (comparison_scalar X M β * η) = exists_nonarchimedean_approximation * (δ + y.val (M.par β * a + M.par (S.adj_100 β) * a')) / (2 * c) := by
    rw [← hR]
    field_simp
  have e2 : X.exists_residue_specialization y' (comparison_scalar X M β * η) =
      exists_nonarchimedean_approximation * (δ + y'.val (M.par β * a + M.par (S.adj_100 β) * a')) / (2 * c) := by
    rw [← hR']
    field_simp
  have key : δ - (X.exists_residue_specialization y (comparison_scalar X M β * η) + X.exists_residue_specialization y' (comparison_scalar X M β * η)) =
      -(exists_nonarchimedean_approximation * (y.val (M.par β * a + M.par (S.adj_100 β) * a') + y'.val (M.par β * a + M.par (S.adj_100 β) * a'))) /
        (2 * c) := by
    rw [e1, e2]
    rcases hδ with rfl | ⟨rfl, rfl⟩
    · field_simp
      ring
    · field_simp
      ring
  have hbc : 0 < b c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc)
  rw [key, map_div₀, Valuation.map_neg, map_mul, map_mul, hb2, one_mul, div_le_iff₀ hbc]
  exact mul_le_mul_of_nonneg_left hμ zero_le

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_subring_local_section_condition
