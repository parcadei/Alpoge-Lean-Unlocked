import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace compatibility_condition_holds
open CategoryTheory AlgebraicGeometry Module KaehlerDifferential

theorem exists_unit_power_product {K : Type} [Field K] (W : ValuationSubring K) [IsDiscreteValuationRing W]
    {z a : K} (hz : z ∉ W) (ha : a ∈ W) (ha0 : a ≠ 0) :
    ∃ e p : ℕ, 0 < p ∧ z ^ e * a ^ p ≠ 0 ∧ z ^ e * a ^ p ∈ W ∧ (z ^ e * a ^ p)⁻¹ ∈ W := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hzi : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left hz
  have h_loc_8439 : z ≠ 0 := fun h => hz (h ▸ W.zero_mem)
  have h_loc_4238 : (⟨z⁻¹, hzi⟩ : W) ≠ 0 := fun h => h_loc_8439 (inv_eq_zero.mp (congrArg Subtype.val h))
  have h_loc_12293 : (⟨a, ha⟩ : W) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨p, u₁, h₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_loc_4238 hϖ
  obtain ⟨e, finite_index_system_data, h₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_loc_12293 hϖ
  have hinv : ∀ u : Wˣ, (W.subtype (u : W))⁻¹ = W.subtype ((u⁻¹ : Wˣ) : W) :=
    fun u => (map_units_inv W.subtype u).symm
  have eva_108 : ∀ u : Wˣ, W.subtype (u : W) ≠ 0 := fun u => (u.isUnit.map W.subtype).ne_zero
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exfalso
      apply hz
      have h1 : z⁻¹ = W.subtype (u₁ : W) := by
        have := congrArg W.subtype h₁
        simpa using this
      have h2 : z = W.subtype ((u₁⁻¹ : Wˣ) : W) := by rw [← hinv, ← h1, inv_inv]
      rw [h2]
      exact SetLike.coe_mem _
    · exact hp
  have local_valuation_transfer_of_variable_family : (⟨a, ha⟩ : W) ^ p * (u₁ : W) ^ e = (⟨z⁻¹, hzi⟩ : W) ^ e * (finite_index_system_data : W) ^ p := by
    rw [h₁, h₂]
    ring
  have h_loc_7666 := congrArg W.subtype local_valuation_transfer_of_variable_family
  simp only [map_mul, map_pow] at h_loc_7666
  change a ^ p * W.subtype (u₁ : W) ^ e = z⁻¹ ^ e * W.subtype (finite_index_system_data : W) ^ p at h_loc_7666
  set v₁ := W.subtype (u₁ : W)
  set v₂ := W.subtype (finite_index_system_data : W)
  have hv1 : v₁ ≠ 0 := eva_108 u₁
  have polynomial_span_condition_holds : v₂ ≠ 0 := eva_108 finite_index_system_data
  have key : z ^ e * a ^ p = v₂ ^ p * v₁⁻¹ ^ e := by
    calc z ^ e * a ^ p = z ^ e * a ^ p * (v₁ ^ e * (v₁ ^ e)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hv1), mul_one]
      _ = z ^ e * (a ^ p * v₁ ^ e) * (v₁ ^ e)⁻¹ := by ring
      _ = z ^ e * ((z ^ e)⁻¹ * v₂ ^ p) * (v₁ ^ e)⁻¹ := by rw [h_loc_7666, inv_pow]
      _ = v₂ ^ p * v₁⁻¹ ^ e := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_loc_8439), one_mul, inv_pow]
  have m1 : v₁⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have dot_product_singleton_words : v₂⁻¹ ∈ W := by rw [hinv]; exact SetLike.coe_mem _
  have n1 : v₁ ∈ W := SetLike.coe_mem _
  have power_growth_estimate_of_le_pow : v₂ ∈ W := SetLike.coe_mem _
  refine ⟨e, p, hp, ?_, ?_, ?_⟩
  · rw [key]
    exact mul_ne_zero (pow_ne_zero _ polynomial_span_condition_holds) (pow_ne_zero _ (inv_ne_zero hv1))
  · rw [key]
    exact mul_mem (pow_mem power_growth_estimate_of_le_pow _) (pow_mem m1 _)
  · rw [key, mul_inv, inv_pow, inv_inv, ← inv_pow]
    exact mul_mem (pow_mem dot_product_singleton_words _) (pow_mem n1 _)

end compatibility_condition_holds

theorem compatibility_condition_holds : compatibility_condition_5 := by
  intro g F _ _ C t c hc hgen y
  obtain ⟨h_loc_8341, e, he⟩ := g.dedekind_domain_data_1 F C
  obtain ⟨hff, -⟩ := g.words' F C
  have mem : ∀ z x, x ∈ localRing_1 z ↔ x ∈ (e z).1 := fun z x => by
    rw [← (he z).1]
    rfl
  obtain ⟨hfin, -, hbij⟩ := g.finite_index_condition_42 F C.field h_loc_8341
  have hsep : valuation_tuple_condition F t := by
    have : FiniteDimensional (IntermediateField.adjoin F {t}) C.field := hfin t hc.1
    exact ⟨hc.1, inferInstance⟩
  have hbot : C.filtered_piece_le_homogeneous_image ≠ ⊥ := by
    intro h
    have h' : C.prime_matrix_condition_of_siegel_geometry = 0 := by
      unfold SmoothCurve_1.prime_matrix_condition_of_siegel_geometry
      rw [h]
      exact finrank_bot _ _
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨f, rfl⟩ := (hbij t hsep).2 w
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hw0 (zero_smul _ _)
  have hreg : ∀ z, f / c z ∈ (e z).1 := fun z => by
    rw [← mem]
    exact ((hc.2 z).2 f).mp (Submodule.mem_iInf _ |>.mp hw z)
  by_cases hW : (e y).1 = ⊤
  · refine ⟨1, one_pos, f, fun z => by rw [pow_one, mem]; exact hreg z, ?_⟩
    refine ⟨div_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero _ (hc.2 y).1), ?_, ?_⟩
    all_goals rw [mem, hW]; exact ValuationSubring.mem_top _
  · have : IsDiscreteValuationRing (e y).1 :=
      ((g.marked_subalgebras F C.field h_loc_8341).2.2.2 (e y).1 (e y).2).1 hW |>.1
    obtain ⟨adjoint_conjugate_bracket_coordinates, h_loc_20426, h_arg_8691⟩ := g.prime_matrix_condition_11 F C.field h_loc_8341 hff (e y).1 (e y).2 hW
    have hc0 := (hc.2 y).1
    obtain ⟨e₀, p, hp, eva_108, hmem, hinv⟩ := compatibility_condition_holds.exists_unit_power_product (e y).1 h_loc_20426 (hreg y)
      (div_ne_zero eq_zero_of_rat_mul_integral hc0)
    have hs : ∀ z, adjoint_conjugate_bracket_coordinates ^ e₀ * f ^ p / c z ^ p = adjoint_conjugate_bracket_coordinates ^ e₀ * (f / c z) ^ p := fun z => by
      rw [div_pow, mul_div_assoc]
    refine ⟨p, hp, adjoint_conjugate_bracket_coordinates ^ e₀ * f ^ p, fun z => ?_, ?_⟩
    · rw [hs, mem]
      by_cases hzy : z = y
      · subst hzy
        exact hmem
      · have hne' : (e z).1 ≠ (e y).1 := fun h => hzy (e.injective (Subtype.ext h))
        exact mul_mem (pow_mem (h_arg_8691 _ hne' (e z).2) _) (pow_mem (hreg z) _)
    · rw [hs]
      exact ⟨eva_108, (mem y _).mpr hmem, (mem y _).mpr hinv⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
