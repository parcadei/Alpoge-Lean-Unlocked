import P.UniformComplexityCondition_M67880
set_option autoImplicit false

namespace PolynomialMatrix_4.X
open SiegelGeometry
variable {g : ℕ} {𝓕 : Set (WittCoordinateLift g → ℂ)} {Γ : Subgroup (GermExpressionBound g)}

theorem search_values_bdd_above (h : search_procedure_spec 𝓕 Γ) (W : Set (WittCoordinateLift g)) : BddAbove (exists_convex_interpolation_data 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem dimension_mono (h : search_procedure_spec 𝓕 Γ) (W W' : Set (WittCoordinateLift g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (search_values_bdd_above h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem invariant_closed_set_comparison (h : search_procedure_spec 𝓕 Γ) (W W' : Set (WittCoordinateLift g)) (hW : matrix_domain_condition 𝓕 W) (hW' : matrix_domain_condition 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ exists_convex_interpolation_data 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (search_values_bdd_above h W)
  refine le_csSup (search_values_bdd_above h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem local_derivation_defect_le_dim_sub {W T : Set (WittCoordinateLift g)} (hT : dyadic_derivation_condition Γ T) (h_le_8599 : W ⊆ T) :
    local_derivation_defect 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold local_derivation_defect
  have h : sInf {n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_le_8599, rfl⟩
  omega

theorem exists_least_orbit_closure
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (h_loc_11777 : ∀ W, matrix_domain_condition 𝓕 W → ∃ S, IsLeast {S | dyadic_derivation_condition Γ S ∧ W ⊆ S} S) {W : Set (WittCoordinateLift g)}
    (hW : matrix_domain_condition 𝓕 W) :
    ∃ T, dyadic_derivation_condition Γ T ∧ W ⊆ T ∧ (∀ T', dyadic_derivation_condition Γ T' → W ⊆ T' → T ⊆ T') ∧
      local_derivation_defect 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, h_le_8599⟩, hei_109⟩ := h_loc_11777 W hW
  refine ⟨T, hT, h_le_8599, fun T' h₁ h₂ => hei_109 ⟨h₁, h₂⟩, ?_⟩
  unfold local_derivation_defect
  have eva_108 : ({n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_le_8599, rfl⟩
  obtain ⟨S, hS, h_loc_8291, hSn⟩ := Nat.sInf_mem eva_108
  have h₁ : sInf {n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_le_8599, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (hei_109 ⟨hS, h_loc_8291⟩)
  have h₃ : sInf {n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem exists_ring_model_of_galois_rat_func (h : search_procedure_spec 𝓕 Γ) {S V : Set (WittCoordinateLift g)} (hS : dyadic_derivation_condition Γ S) (h_le_3214 : V ⊆ S) :
    ∀ W, coordinate_triple_condition 𝓕 Γ S V W → ∃ Q, (domain_pair_condition 𝓕 Γ V Q ∧ coordinate_triple_condition 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := dimension_mono h
  have hlt := invariant_closed_set_comparison h
  rintro W ⟨T, hT, -, h_arg_14233, hdim⟩
  have hW : matrix_domain_condition 𝓕 W := h_arg_14233.prop.1
  have hWV : W ⊆ V := fun x hx => (h_arg_14233.prop.2 hx).1
  have h_le_8599 : W ⊆ T := fun x hx => (h_arg_14233.prop.2 hx).2
  have h_lt_850 : local_derivation_defect 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := local_derivation_defect_le_dim_sub (𝓕 := 𝓕) hT h_le_8599
    omega
  set D : Set ℕ := {d | ∃ W', matrix_domain_condition 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    local_derivation_defect 𝓕 Γ W' ≤ local_derivation_defect 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have h_loc_14352 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_loc_6824 : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, h_arg_4670, -, rfl⟩
    exact hmono _ _ h_arg_4670⟩
  obtain ⟨U, hU, hWU, hUV, h_loc_23227, hdU⟩ := Nat.sSup_mem h_loc_14352 h_loc_6824
  have h_loc_20420 : domain_pair_condition 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_arg_1634 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_arg_1634, hcon.trans h_loc_23227, rfl⟩
    have h₁ := le_csSup h_loc_6824 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_loc_11777, h_arg_14401⟩ := exists_least_orbit_closure hmono h.2.2.2 hU
  refine ⟨U, ⟨h_loc_20420, T', hT', h_loc_11777 S hS (hUV.trans h_le_3214),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_arg_10999⟩ hUY
    by_contra h_loc_304
    have hss : U ⊂ Y := ⟨hUY, h_loc_304⟩
    have h₁ := h_loc_20420.2.2 Y hY hss (h_arg_10999.trans Set.inter_subset_left)
    have h₂ := local_derivation_defect_le_dim_sub (𝓕 := 𝓕) hT'
      (h_arg_10999.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem scalar_integrality_implies_bound {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) → search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ) (h : derivation_scalar_integrality g M C κ) :
    uniform_complexity_condition g M C κ := fun Γ hΓ S V hS hV h_le_3214 δ D e K he hK hc => by
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V Q ∧ coordinate_triple_condition (filtered_piece_le_homogeneous_image Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, map_ring_bifiltration_exp_mul_exp Q a.1⟩,
    exists_ring_model_of_galois_rat_func (hs Γ hΓ) hS h_le_3214⟩

theorem polynomial_system_consequence (int_109 : matrix_differential_hypothesis_1) (h : residue_model_polynomial_vector_condition) : directional_derivative_condition := fun g M h0 h1 =>
  scalar_integrality_implies_bound (fun Γ hΓ => (int_109 g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end PolynomialMatrix_4.X
