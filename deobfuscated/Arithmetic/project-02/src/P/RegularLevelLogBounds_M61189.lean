import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace weighted_witt_matrix_condition

open IsLocalRing

theorem regular_level_log_bounds (M : ProjectiveImageCriterion) (Γ : DifferentialMatrixModel M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.extended_coordinate_values Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have h_loc_10644 : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.extended_coordinate_values Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (h_loc_10644 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (h_loc_10644 b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (h_loc_10644 _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, h_loc_10644 b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end weighted_witt_matrix_condition

theorem intermediate_valuation_property_1 : field_compatibility_1 := by
  intro _ hFG h_loc_5202 h_loc_22298 hDL h_loc_4534 h_ne_zero_828 h_arg_4314 h_mem_2065 h_loc_23519 M Γ g hg
  have h_loc_321 := h_mem_2065 M Γ
  obtain ⟨g', hg'⟩ : ∃ g', rational_bivariate_degree_condition M.extended_coordinate_values Γ.L g' :=
    ⟨_, ((hFG M.extended_coordinate_values Γ.L).1 _).2 ⟨h_loc_321, rfl⟩⟩
  have hle := h_loc_23519 M Γ g g' hg hg'
  have h_loc_19571 : sharp_mordell_conjecture M.extended_coordinate_values Γ.L := h_loc_321.1
  have h_loc_3124 : sharp_mordell_conjecture M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, h_loc_8429⟩ := hg
  obtain ⟨h_loc_792, h_arg_1644, h_loc_18912⟩ := h_loc_8429 ψ hψ
  obtain ⟨Z⟩ := h_ne_zero_828 M Γ ψ h_loc_792
  obtain ⟨hsum, h_loc_23654⟩ := h_arg_4314 M Γ ψ Z h_loc_792
  have := h_arg_1644
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with h_arg_13580
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, field_condition_of_dehomogenization_1, h_loc_14963, h_loc_19086⟩ := h_loc_5202 M.extended_coordinate_values Γ.L h_loc_19571 h_loc_321 _ _ Z.divisor hS
  rw [hsum] at h_loc_14963
  obtain ⟨exists_symplectic_action_with_shift, hN1⟩ := Filter.eventually_atTop.1 h_loc_18912
  obtain ⟨-, -, h_loc_14162⟩ := hg'.2 y (hnr y field_condition_of_dehomogenization_1)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 h_loc_14162
  set d := Module.finrank (IntermediateField.adjoin M.extended_coordinate_values {y}) Γ.L with h_arg_11332
  set m := exists_symplectic_action_with_shift + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨h_finite_52, -, -⟩ := h_loc_22298 M.F M.K h_loc_3124 ψ (e * m) h_loc_792
  obtain ⟨h_arg_7842, h_loc_5328, -⟩ := h_loc_22298 M.extended_coordinate_values Γ.L h_loc_19571 y m field_condition_of_dehomogenization_1
  obtain ⟨E', h_arg_14781, h_arg_204⟩ := h_loc_4534 M Γ _ h_finite_52
  have h_le_7954 : E' ≤ bounded_degree_values M.extended_coordinate_values y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [h_arg_14781] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [h_loc_19086]
    exact h_loc_23654 (e * m) f hf
  have hAB := Submodule.finrank_mono h_le_7954
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ h_loc_14963
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have h_diff_20 : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have h_loc_5482 : E' = bounded_degree_values M.extended_coordinate_values y m := Submodule.eq_of_le_of_finrank_eq h_le_7954 (by omega)
  have h_loc_22616 : y ^ m ∈ bounded_degree_values M.extended_coordinate_values y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.extended_coordinate_values {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.extended_coordinate_values {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ field_condition_of_dehomogenization_1.ne_zero)]
      exact isIntegral_one
  rw [← h_loc_5482] at h_loc_22616
  have h_mem_779 : y ^ m ∈ (E' : Set Γ.L) := h_loc_22616
  rw [h_arg_14781] at h_mem_779
  obtain ⟨φ, h_mem_2311, hφ⟩ := h_mem_779
  have hφt : Transcendental M.extended_coordinate_values (Γ.ρ φ) := hφ ▸ field_condition_of_dehomogenization_1.pow hm0
  obtain ⟨h_loc_7227, hfd⟩ := hDL M.F M.K M.extended_coordinate_values Γ.L Γ.V Γ.ρ φ Γ.exists_theta_mem_mul_with_smul_identity (weighted_witt_matrix_condition.regular_level_log_bounds M Γ) hφt
  obtain ⟨-, h_arg_10154, -⟩ := h_loc_8429 φ.1 (hnr _ h_loc_7227)
  have h1 := (hfd h_arg_10154).2
  have h2 := (h_loc_22298 M.F M.K h_loc_3124 ψ (e * m) h_loc_792).2.2 φ.1 h_mem_2311 h_loc_7227
  have h3 := h_loc_5328 hm0
  rw [← hφ] at h3
  rw [← h_arg_13580] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans h_diff_20).ge)⟩

end w_arith.SmoothCurve_1
