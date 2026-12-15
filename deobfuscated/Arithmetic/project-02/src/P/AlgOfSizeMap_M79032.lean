module
public import P.AlgebraicIndependentIffRat_M57073
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem alg_of_size_map_1 {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : Alg_102 g w x) : Alg_102 g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem point_coordinate_subset_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ)
    (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) (δ : S.G.FieldValuedPoint L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.field_point_coordinate_condition_1 g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (definable_exists_of_reindexing : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).BaseChangeCompatibility definable_exists_of_reindexing) (hxo : definable_exists_of_reindexing h_loc_18639 = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, Alg_102 (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, Alg_102 (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, Alg_102 (G^[4] g) y (definable_exists_of_reindexing l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, Bounded_1 g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        Alg_102 (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : Pol_100.is_adapted_family G := hT.1.2.1
  have hζ : ∀ l, Alg_102 g y (i₀ (ζ l)) := fun l =>
    alg_of_size_map_1 i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (int_109.2.2.2 l)
  have hb : ∀ l, Alg_102 g y (i₁ (b l)) := fun l =>
    alg_of_size_map_1 i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.le_iterate_of_growth 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := SmoothHomogeneousPresentation.homogeneous_chart_point_comparison S hR hG hS hyi
      (S.G.base_change_compatibility_map S.homogeneous (i₀.restrictScalars S.k) int_109.2.1)
      (S.G.base_change_compatibility_map S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.exists_nonzero_smul_of_common_image hxh
    have hxl : ∀ m, definable_exists_of_reindexing m = u * z m := fun m => by simpa using congrFun hu m
    have h_loc_8439 : z h_loc_18639 ≠ 0 := fun h => by simpa [h] using (hxl h_loc_18639).symm.trans hxo
    have hu' : u = (z h_loc_18639)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl h_loc_18639).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.add_le_iterate_succ_of_le_iterate_2 3 g; omega)
    have hd := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size hR hyi z hzs (a := X l) (b := X h_loc_18639) ((degree_coeff_bound_variable l).mono h1)
      ((degree_coeff_bound_variable h_loc_18639).mono h1) (by simpa using h_loc_8439)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have differential_eq : 2 ≤ G g := by have := hG.add_two_le_majorant_1 g; omega
    have hy : ∀ i, Alg_102 (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable _)).mono differential_eq, by simp⟩
    have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
    have eva_108 : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size hR hyi y hy (a := 1) (b := rename Sum.inl p) (bounded_of_variable_or_constant _)
      ((hp.rename _).mono h_le_7478) eva_108
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.iterate_le_size_add_mul (i := 2) (j := 4) (by norm_num) le_rfl)

end Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
