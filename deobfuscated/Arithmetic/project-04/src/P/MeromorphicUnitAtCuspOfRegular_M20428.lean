import P.ModelLiftingPrinciples_M40020

noncomputable section

open Filter Set Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem meromorphic_unit_at_cusp_of_regular {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {L : X → ℝ}
    (hL : U.regular_real_function L) : U.IsMeromorphicUnitAtCusp L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem radial_contraction_bound_1 (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n}
    {L : X → ℝ} {K K' : Set (Space_1 n)} {C₀ C₁ c : ℝ} (hU : U.radial_contraction_and_connected) (hL : U.regular_real_function L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.Isc_100 π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).exists_nearby_value_with_bounded_finset ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (h_loc_5548 : ∀ (X : Type) [TopologicalSpace X] (U' : BoundaryClosedFlags X n) (V : Submodule ℂ (X → ℂ)), U'.radial_contraction_condition →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.DifferentiablePointGerm f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.exists_nearby_value_with_bounded_finset ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.finrank_adjoin_le_card_of_galois_labels * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.Isc_100 π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).derivation_coordinate_valuation (L ∘ π))) :
    ∃ f ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.finrank_adjoin_le_card_of_galois_labels * ‖f w‖ ^ 2 := by
  have hcov := exists_bihomogeneous_coordinates.cover n X X' U π e hU.1 hπ
  have h_loc_16687 : (U.pull π).radial_contraction_condition := hcov.1
  have h_loc_3113 : (U.pull π).IsMeromorphicUnitAtCusp (L ∘ π) := hcov.2.2.2.2.2.1 L (meromorphic_unit_at_cusp_of_regular hL)
  have hfin := ((exists_bihomogeneous_coordinates.module_condition n X' (U.pull π) h_loc_16687).2 (L ∘ π) h_loc_3113).2.1
  have hlo_136 := (exists_bihomogeneous_coordinates.mass n X' (U.pull π) h_loc_16687).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).derivation_coordinate_valuation (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π) := fun f hf => (Set.ext_iff.1 hlo_136 f).1 hf
  have house_zero_2 : ∀ f ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf h_mem_816
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have hlo_158 : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [h_mem_816 z hz.1 hlo_158])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).derivation_coordinate_valuation (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, h_ne_zero_128, hK1, w, hw, h_arg_9750, hrank⟩ := h_loc_5548 X' (U.pull π) V h_loc_16687 rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, house_zero_2 f (hmem f hf)⟩
  have hfb := hmem f h_ne_zero_128
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, h_arg_9750, ?_⟩
  have exists_weighted_homogeneous_monic_relation : ((U.pull π).finrank_adjoin_le_card_of_galois_labels : ℝ) = e * U.finrank_adjoin_le_card_of_galois_labels := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.finrank_adjoin_le_card_of_galois_labels * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).finrank_adjoin_le_card_of_galois_labels * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.finrank_adjoin_le_card_of_galois_labels * ‖f w‖ ^ 2) := by rw [exists_weighted_homogeneous_monic_relation]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem abstract_relation_condition_holds : abstract_relation_condition := by
  intro exists_bihomogeneous_coordinates h_loc_8750 h_loc_2730 h_arg_3415 h_loc_23776 n d A X Z h_arg_14347 h_arg_10900 h_loc_12112 U y π ι L c hU hy hinj positive_matrix_family_data hL hc h_exists_106
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := h_loc_2730 n X U L hU hL
  obtain ⟨K', C₁, hK', h_loc_5548⟩ := h_arg_3415 n U.Δ K hK
  have hcover : ∀ j, U.Isc_100 ((A.F j).proj y) (A.F j).deg := fun j => (h_loc_8750 d X y hy hinj).1 (A.F j) n U
  have h_loc_2874 : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).derivation_coordinate_valuation (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).derivation_coordinate_valuation (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.finrank_adjoin_le_card_of_galois_labels * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).derivation_coordinate_valuation (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        radial_contraction_bound_1 exists_bihomogeneous_coordinates hU hL hbound h_loc_5548 (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb h_arg_10780 h_arg_10504 using h_loc_2874
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (positive_matrix_family_data.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have h_loc_7585 : IsInvariantCoveringOn A.G π U.Ω :=
    { covering := fun x _ => positive_matrix_family_data.1.covering x (mem_univ x)
      cont := positive_matrix_family_data.1.cont
      inv := positive_matrix_family_data.1.inv
      surj := fun x _ => positive_matrix_family_data.1.surj x (mem_univ x)
      trans := fun z z' _ h => positive_matrix_family_data.1.trans z z' (mem_univ _) h }
  have h_loc_17325 : Continuous π := continuousOn_univ.1 (by simpa using positive_matrix_family_data.1.covering.continuousOn)
  have h_cont_83 : ContinuousOn L U.Ω :=
    ((exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1).2.2.2.2.2.2.2.2 L (meromorphic_unit_at_cusp_of_regular hL)).1
  have h_loc_23680 : ∀ j, (U.pull π).DifferentiablePointGerm (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (h_loc_17325.prodMk ((A.quotient j).1.comp positive_matrix_family_data.2.1)).subtype_mk (hq j)
    have h_exists_69 : (U.pull ((A.F j).proj y)).evaluation_chart_condition O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) h_exists_69
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have h_loc_7251 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 h_loc_7251] with j hj k z hz
    have h_inj_63 : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra eva_108
      refine hj (g, g') (Finset.mk_mem_product hg hg') eva_108 ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [positive_matrix_family_data.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact positive_matrix_family_data.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) h_inj_63).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := h_arg_10780 j (π z) hz _ hB
  have hM : 0 < C₁ * U.finrank_adjoin_le_card_of_galois_labels := by
    obtain ⟨j, hj⟩ := h_exists_106.exists
    obtain ⟨w, -, -, hw⟩ := h_arg_10504 j hj
    by_contra hneg
    have : C₁ * U.finrank_adjoin_le_card_of_galois_labels * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.finrank_adjoin_le_card_of_galois_labels)) := Real.sqrt_pos.2 (div_pos hc hM)
  have h_loc_16619 : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.finrank_adjoin_le_card_of_galois_labels)) ≤ ‖s j z‖ := by
    refine h_exists_106.mono fun j hj => ?_
    obtain ⟨w, h_arg_12095, hwK, hwc⟩ := h_arg_10504 j hj
    obtain ⟨z₀, hz₀⟩ := positive_matrix_family_data.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have h_loc_5649 : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, positive_matrix_family_data.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [positive_matrix_family_data.2.2.2 z₀]; exact hinj _) h_loc_5649
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (positive_matrix_family_data.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [positive_matrix_family_data.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [positive_matrix_family_data.1.inv]; rw [hz₀]; exact h_arg_12095
    · rw [positive_matrix_family_data.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.finrank_adjoin_le_card_of_galois_labels)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.finrank_adjoin_le_card_of_galois_labels) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact h_loc_23776 n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.finrank_adjoin_le_card_of_galois_labels))) s hU.1 h_loc_7585 h_cont_83 hK' hc' h_loc_23680
    hsum h_loc_16619

end w_arith.PolynomialLinearAlgebra_1.Order
