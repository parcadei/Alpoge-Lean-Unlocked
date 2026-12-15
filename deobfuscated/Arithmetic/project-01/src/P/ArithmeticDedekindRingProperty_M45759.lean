module
public import P.WittCoordinateRelations_M53833
public import P.ExistsAnalyticInverseAdd_M04009

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron_1 valuation_realizes_local_ring

public theorem arithmetic_dedekind_ring_property : ring_extension_condition := by
  intro K₀ L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g s w O T v hlo_119 hch transcendence_basis_scaled_option hvc cut
  classical
  have h_iff_47 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, height_linear_forms_le⟩ := K₀.discriminant_and_growth_bounds L K F a ψ nonvanishing_on_closed_ball_of_frequently
  have h_loc_13319 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : base_field), (S : Set F) ⊆ K₁ ∧
      algebraMap base_field F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → rational_derivation_coordinate_condition_1 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* base_field := algebraMap L₁ base_field
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, szp_100⟩ := height_linear_forms_le L₁ b a' hab
    obtain ⟨ψ', h_loc_19099, h_arg_14072, hrange⟩ := szp_100 K' hK'
    obtain ⟨w', hw'⟩ := exists_refining_valuation_subring s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_loc_11385 : IsAbovePlace_1 w w' := height_one_place_compatibility hab hlo_119 hw'
    have h_loc_2970 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, h_arg_14072]
    have h_loc_6697 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_loc_19099.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_ne_126, h_loc_19293⟩ := ideal_class_condition_7.exists_uniformizer_and_local_fractions L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_loc_11385
      (fun x => by rw [Valuation.comap_apply, h_loc_2970]; exact h_iff_47 x)
      (fun c => by rw [Valuation.comap_apply, h_loc_6697]; exact hw' c)
    rw [Valuation.comap_apply, h_loc_6697] at hr1
    simp only [Valuation.comap_apply, h_loc_6697] at h_ne_126
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_ne_126 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_loc_6697, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | form_nonneg_of_mem
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n form_nonneg_of_mem] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ rational_derivation_coordinate_condition_1 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, h_arg_14072]
        exact ⟨(h_iff_47 o).2 ho, derivation_of_smooth_local_coordinates nonvanishing_on_closed_ball_of_frequently hch (fun z hz => (h_iff_47 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_loc_19099.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), derivation_coordinate_algebra_map v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_le_308 : Set.range a' = (L₁ : Set base_field) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_le_308]
      exact hS
    · rw [← RingHom.comp_apply, h_loc_19099.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_ne_126 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, field_condition_of_dehomogenization_1⟩ := h_loc_19293 y hx1
      simp only [Valuation.comap_apply] at hvt
      have exc_101 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have height_ratio_le : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← field_condition_of_dehomogenization_1, map_mul, mul_inv_cancel_right₀ exc_101]
      rw [height_ratio_le]
      exact (hA z hz).2.mul ((hA t ht).2.exi_104 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.dual_integral_subgroup_condition L K F a ψ nonvanishing_on_closed_ball_of_frequently g 1 T).1).1 transcendence_basis_scaled_option, fun i => (h_iff_47 _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, uniformizer_ne_zero_1, h_loc_6046, h_ne_126, -⟩ := h_loc_13319 S
    exact ⟨K₁, π, hS, hπ, uniformizer_ne_zero_1, h_loc_6046, h_ne_126⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_loc_13319 {f}
    exact hfr f (hS (by simp)) hf

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
