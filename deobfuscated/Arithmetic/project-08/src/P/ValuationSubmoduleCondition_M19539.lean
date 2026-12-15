import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem valuation_submodule_condition_1 : valued_subfield_axiom := by
  intro h_loc_3615 formHeight_1 h_arg_2738 h_loc_4534 h_loc_4808 h_loc_9872 M Γ g g' hg hg'
  obtain ⟨c, hc, h_mem_256, z, hz, -⟩ := Γ.tangent_finrank_eq_trdeg_of_adjoin_eq_top
  have hsep : valuation_tuple_condition M.F c.2 := (h_arg_2738 M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (h_loc_3615 M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, h_loc_8429⟩ := ((formHeight_1 M.F M.K).1 g).mp hg
  have h_loc_11228 : FiniteDimensional M.F (joint_arithmetic_bounds M.F M.K) := ((formHeight_1 M.F M.K).2 M.function).1
  obtain ⟨h_loc_20474, h_mem_2490⟩ := ((formHeight_1 M.extended_coordinate_values Γ.L).1 g').mp hg'
  have h_finite_55 : FiniteDimensional M.extended_coordinate_values (joint_arithmetic_bounds M.extended_coordinate_values Γ.L) := ((formHeight_1 M.extended_coordinate_values Γ.L).2 h_loc_20474).1
  obtain ⟨-, -, -, -, hD, -⟩ := h_loc_4808 M Γ z c hc h_mem_256 hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (joint_arithmetic_bounds M.F M.K).comap e.toLinearMap
  have is_unit_of_matrix_base_change : E.map e.toLinearMap = joint_arithmetic_bounds M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let odd_box_size_mul_square : E ≃ₗ[M.F] joint_arithmetic_bounds M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ is_unit_of_matrix_base_change)
  have h_loc_16865 : FiniteDimensional M.F E := LinearEquiv.finiteDimensional odd_box_size_mul_square.symm
  obtain ⟨E', hle_121, hrk⟩ := h_loc_4534 M Γ E h_loc_16865
  let psi_cast_add : E' →ₗ[M.extended_coordinate_values] Ω[Γ.L⁄M.extended_coordinate_values] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, psi_cast_add s ∈ joint_arithmetic_bounds M.extended_coordinate_values Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [hle_121] at hs
    obtain ⟨f, hf, pairing_sub_left⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ joint_arithmetic_bounds M.F M.K := by
      rw [hz]; exact hf
    have := h_loc_9872 M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ z) ∈ joint_arithmetic_bounds M.extended_coordinate_values Γ.L
    rw [← pairing_sub_left]; exact this
  let ψ : E' →ₗ[M.extended_coordinate_values] joint_arithmetic_bounds M.extended_coordinate_values Γ.L := LinearMap.codRestrict _ psi_cast_add hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.extended_coordinate_values Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← h_loc_8429, ← h_mem_2490, ← odd_box_size_mul_square.finrank_eq, ← hrk]
  exact hle

end w_arith.SmoothCurve_1
