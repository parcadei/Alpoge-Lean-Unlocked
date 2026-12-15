import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



theorem is_unit_at_div_1 {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : is_unit_at z a) (hb : is_unit_at z b) :
    is_unit_at z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem core_auxiliary_bound : finiteness_condition_3 := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, h_mem_1629, polynomial_degree_condition_holds_11, δ, -, -, hδ⟩, hu⟩ := Φ.exists_chart_for_parameter_fiber y
  have h_loc_17223 : is_unit_at y (e / Φ.c y) := hu y hyU
  have h_mem_2362 : Φ.c y ≠ 0 := fun h => h_loc_17223.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => h_loc_17223.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | is_unit_at z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have h_mem_1530 : y ∈ (U : Set Φ.X) ∩ {z | is_unit_at z (e / Φ.c y)} := ⟨hyU, h_loc_17223⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | is_unit_at z (e / Φ.c y)},
      is_unit_at z (Φ.c y / Φ.c z) := by
    rintro z ⟨h_loc_11508, hz⟩
    have h_lt_176 : is_unit_at z (e / Φ.c z) := hu z h_loc_11508
    have hcz : Φ.c z ≠ 0 := fun h => h_lt_176.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact is_unit_at_div_1 h_lt_176 hz
  refine ⟨h_mem_2362, Filter.mem_of_superset (hO.mem_nhds h_mem_1530) key,
    fun z hz => key z (hz.mem_open hO h_mem_1530), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨integral_and_residue_independent, S, hsS⟩, hs0, h_mem_1493, ⟨eventually_eq_chart_transition, A, hA⟩⟩ := (hS h_mem_1629).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have h_loc_1290 : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have h_le_8298 : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ localRing_1 y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have h_loc_8925 : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ localRing_1 y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have h_mem_2232 := hδ S
  rw [hA'] at hDA
  rw [h_loc_1290] at h_mem_2232
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem h_mem_1493 (sub_mem h_le_8298 (mul_mem hf h_loc_8925))) h_loc_17223.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, h_mem_2232] at hl
  unfold SchemeFamilyOverRationals.ApproximateInvariantBounds
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ h_mem_2362]
  calc KaehlerDifferential.D (Base Φ.π) Φ.K f
      = s⁻¹ • (s • KaehlerDifferential.D (Base Φ.π) Φ.K f) :=
        (inv_smul_smul₀ hs0 _).symm
    _ = s⁻¹ • ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) • e • Φ.θ -
          f • (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) • e • Φ.θ) := by
        rw [hl, add_sub_cancel_right]
    _ = _ := by
        simp only [smul_smul, ← sub_smul]
        congr 1
        ring

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
