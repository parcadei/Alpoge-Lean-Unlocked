import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Set Filter

namespace w_arith.PolynomialLinearAlgebra_1.Core

private lemma sum_three_smul_basis {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c m : ℝ} (h₀ : B 0 = α)
    (h₁ : B 1 = m • ψ + c • α) (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 1 + c * z 2) • α + (m * z 1) • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_add_single_smul {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem matrix_differentiability_criterion_1 : continuous_extension_condition_9 := by
  intro l e between continuous_differentiability n m X _ A U ψ κ θ hlo_122 ε hε
  have h_loc_8305 := hlo_122.matrix_bound_of_analytic_bound
  have h_loc_16687 := h_loc_8305.1
  have hm : (0 : ℝ) < m := by exact_mod_cast hlo_122.pos
  have hm0 : (m : ℝ) ≠ 0 := hm.ne'
  obtain ⟨c₁, h_mem_1113, h_loc_13352⟩ := hlo_122.free
  have hfα : U.SeparatedBasisData U.α := (l.germ_control_of_bounded_norm _ X U h_loc_16687).2.2.2.2.2.2.1
  have h_loc_3113 : ∀ φ, U.SeparatedBasisData φ → U.IsMeromorphicUnitAtCusp φ := fun φ h => Submodule.subset_span h
  have h_loc_20484 : U.IsMeromorphicUnitAtCusp ((c₁ : ℝ) • U.α) := by
    have := h_loc_3113 _ hfα
    unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at *
    exact Submodule.smul_mem _ _ this
  have h_loc_3193 : U.IsMeromorphicUnitAtCusp κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    have h1 := h_loc_3113 _ h_mem_1113
    unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at *
    rw [h]
    exact sub_mem h1 h_loc_20484
  have h_loc_22233 : U.IsMeromorphicUnitAtCusp ψ := by
    have h : ψ = (m : ℝ)⁻¹ • (((m : ℝ) • ψ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α) := by
      simp [smul_smul, inv_mul_cancel₀ hm0]
    have h1 := h_loc_3113 _ h_loc_13352
    unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at *
    rw [h]
    exact Submodule.smul_mem _ _ (sub_mem h1 h_loc_20484)
  have h_loc_15343 : ∀ a b c : ℝ, U.IsMeromorphicUnitAtCusp (a • U.α + b • ψ + c • κ) := by
    intro a b c
    have h1 := h_loc_3113 _ hfα
    unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h_loc_22233)) (Submodule.smul_mem _ c h_loc_3193)
  have h_loc_6512 : ∀ u : ℤ × ℤ × ℤ,
      U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ u = (u.1 : ℝ) • U.α + ((m : ℝ) * u.2.1) • ψ + (u.2.2 : ℝ) • κ := by
    intro u; funext x; simp only [BoundaryClosedFlags.exists_iterate_close_to_constant, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, (m : ℝ) • ψ + (c₁ : ℝ) • U.α, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = (m : ℝ) • ψ + (c₁ : ℝ) • U.α := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have h_loc_9342 : ∀ i, U.SeparatedBasisData (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using h_loc_13352
    · simpa [hB₂] using h_mem_1113
  have hsum := sum_three_smul_basis hB₀ hB₁ hB₂
  have h_loc_23726 : ∀ z : Fin 3 → ℝ, U.IsMeromorphicUnitAtCusp (∑ i, z i • B i) := fun z => by rw [hsum]; exact h_loc_15343 _ _ _
  obtain ⟨v, wed_100⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.compact_chart_density_gluing (∑ i, z i • B i) := ⟨_, rfl⟩
  have h_le_2234 : LocallyLipschitz v := wed_100 ▸ (e.continuous_derivative_bound n X (Fin 3) U B h_loc_8305 fun i => h_loc_3113 _ (h_loc_9342 i)).1
  have house_nonneg_1 : ∀ z, 0 ≤ v z := fun z => by rw [wed_100]; exact (e.differential_continuity_4 n X U _ h_loc_8305 (h_loc_23726 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [wed_100, h]
    exact (e.differential_continuity_4 n X U _ h_loc_8305 (h_loc_23726 z)).2.1 s hs
  obtain ⟨c, hc⟩ := hlo_122.exact
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0]) := by
    intro x hx hdx
    refine e.limit n (c + 1) v x ![-(c₁ : ℝ), 0, 1] ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0] (2 * n + 4)
      h_le_2234.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [wed_100] at hpos
    obtain ⟨V', l', hl', h_arg_2963, h_loc_7899⟩ := e.differential_continuity_18 n X U _ h_loc_8305 (h_loc_23726 _) hpos ε' hε'
    obtain ⟨elliptic_quotient_parameter, h_loc_23247⟩ : ∃ elliptic_quotient_parameter : ℤ × ℤ × ℤ, elliptic_quotient_parameter = (w 0 + c₁ * w 1 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨valuation_nat_eq_one_of_comap_eq, hvc⟩ : ∃ valuation_nat_eq_one_of_comap_eq : ℤ × ℤ × ℤ, valuation_nat_eq_one_of_comap_eq = elliptic_quotient_parameter + (((c + 1 : ℕ) : ℤ), 0, 0) := ⟨_, rfl⟩
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α =
        U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ elliptic_quotient_parameter := by
      rw [hsum, h_loc_6512]; funext x; simp [h_loc_23247]; ring
    have weighted_idempotent_presentation : ∑ i, (fun i => (w i : ℝ)) i • B i = U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ elliptic_quotient_parameter := by
      rw [hsum, h_loc_6512]; funext x; simp [h_loc_23247]
    have h_loc_3983 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 ((c + 1 : ℕ) : ℝ) : Fin 3 → ℝ) i • B i =
        U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ valuation_nat_eq_one_of_comap_eq := by
      rw [hsum, h_loc_6512]; funext x; simp [hvc, h_loc_23247]; ring_nf; simp
    rw [e₀] at h_arg_2963
    have h_loc_9516 : (0 : ℝ) < l' := by exact_mod_cast hl'
    have h_loc_5312 : U.IsMeromorphicUnitAtCusp (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ elliptic_quotient_parameter) := by rw [h_loc_6512]; exact h_loc_15343 _ _ _
    obtain ⟨V, h_arg_14542, h_arg_10354⟩ := continuous_differentiability n c l' X U V' _ h_loc_8305 h_loc_5312 (hc elliptic_quotient_parameter) hl' h_arg_2963
    have h_cont_85 : U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ elliptic_quotient_parameter + ((c : ℝ) + 1) • U.α = U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ valuation_nat_eq_one_of_comap_eq := by
      rw [h_loc_6512, h_loc_6512]; funext x; simp [hvc, h_loc_23247]; ring
    rw [h_cont_85] at h_arg_14542
    obtain ⟨⟨J, blo_104⟩, -⟩ := id h_arg_14542
    have h_loc_3039 := (l.change _ X U V J h_loc_8305 blo_104).2.2.1
    have hH := (e.submodule_condition_of_data n X V blo_104.1).1
    have residue_matrix_finset_property : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.flag_functional (B i)) / (n + 1) = V.flag_functional κ := by
      have eval2_smul_of_is_homogeneous := (hH U.α (h_loc_3039 _ (h_loc_3113 _ hfα))).2.1 c₁
      have log_height_add_le_of_finrank_le := (hH κ (h_loc_3039 _ h_loc_3193)).2.2 _ (h_loc_3039 _ h_loc_20484)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, log_height_add_le_of_finrank_le, eval2_smul_of_is_homogeneous]
      simp
      field_simp
      ring
    refine ⟨V.finrank_adjoin_le_card_of_galois_labels, V'.finrank_adjoin_le_card_of_galois_labels / l' ^ (n + 1), (n + 1) * V'.flag_functional U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.flag_functional (B i), ?_, fun t => ?_, ?_, fun i t => ?_, ?_⟩
    · rw [wed_100, le_div_iff₀ (by positivity), mul_comm]
      exact h_loc_7899
    · refine (e.differential_estimate_2 n X U V' (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ elliptic_quotient_parameter) U.α l' t h_loc_8305 h_loc_5312 hfα h_loc_9516 h_arg_2963).trans_eq ?_
      rw [wed_100]; dsimp only; rw [sum_add_single_smul, weighted_idempotent_presentation, hB₀]
    · push_cast; exact h_arg_10354
    · have h := e.differential_estimate_2 n X U V (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ valuation_nat_eq_one_of_comap_eq) (B i) 1 t h_loc_8305 (by rw [h_loc_6512]; exact h_loc_15343 _ _ _)
        (h_loc_9342 i) one_pos (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [wed_100]; dsimp only; rw [sum_add_single_smul, h_loc_3983]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := between n m M X A U V ψ κ θ valuation_nat_eq_one_of_comap_eq hlo_122 h_arg_14542 η hη
      refine ⟨R, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [residue_matrix_finset_property]; exact ha k hk
      · simpa only [hB₀] using hb' k hk
      · refine (hcc k hk).trans_eq ?_
        rw [wed_100]; dsimp only; congr 2
        rw [hsum, h_loc_6512]
        funext x
        simp [hvc, h_loc_23247, Matrix.vecHead, Matrix.vecTail]
        field_simp
        ring
  obtain ⟨exists_weighted_homogeneous_monic_relation, h_arg_8909, -⟩ := e.weierstrass_ratio_bound n X U h_loc_8305
  have h_loc_13205 := e.finite_differential_condition_5 (Fin 3) v _ h_le_2234 house_nonneg_1 hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.compact_chart_density_gluing (U.α + t • (κ - ψ)) := by
    intro t ht
    have h := h_loc_13205 t ht.le
    have e₁ : v (Pi.single 0 1) = U.compact_chart_density_gluing U.α := by
      rw [wed_100]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0])) =
        U.compact_chart_density_gluing (U.α + t • (κ - ψ)) := by
      rw [wed_100]; dsimp only; rw [hsum]; congr 1; funext x; simp; field_simp; ring
    rw [e₁, e₂, h_arg_8909] at h
    exact lt_of_lt_of_le (by exact_mod_cast exists_weighted_homogeneous_monic_relation) h
  have h_loc_24212 : U.IsMeromorphicUnitAtCusp (κ - ψ) := by
    convert h_loc_15343 0 (-1) 1 using 1
    funext x; simp; ring
  exact e.dual n X U (κ - ψ) h_loc_8305 h_loc_24212 (Or.inl hpos) ε hε

end w_arith.PolynomialLinearAlgebra_1.Core
