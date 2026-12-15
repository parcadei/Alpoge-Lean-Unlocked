module
public import P.HeightLeOfSumBounds_M00297
public import P.LogHeightEqSumOfUnitsOutside_M17116
public import P.ProjectiveHeightFormulaAndNonneg_M27166

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.AffineRatioCover

private theorem polynomial_representation_height_bound {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises_1 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
      (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  have house_zero_2 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_2, logHeight_zero, zero_div]
  have := (projective_height_formula_and_nonneg P F y).2.1
  have := logHeight_nonneg y
  have := log_abs_number_field_discr_nonneg_1 F
  positivity

theorem lift_pair_auxiliary_estimate {G G' : ℕ → ℕ}
    (hL : Lift G G') (h_loc_2020 : Pol_100.EquivariantRadialContraction G) (h_arg_10365 : Field.log_height_bound_of_nonvanishing G) (h_arg_10377 : bombieri_lang_height_condition_2 G)
    (h_loc_9818 : EffectiveHeightBounds.Moc_101.finite_log_bound_arithmetic_polynomial_condition G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T)
    (hB : height_pair_condition_1 g P T m k f)
    (hF : MatrixNormConvexity g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises_1 P.x y) :
    Exceptional_1 (G' (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  classical
  have hG := hL.1
  set d := finrank ℚ F
  obtain ⟨hb1, hb2, h_mem_2364, h_loc_15306⟩ := exists_growth_majorant hL g d
  by_cases hf : f = 0
  · exact Or.inr (polynomial_representation_height_bound hf hq F y hy)
  have h_loc_24806 := hB.1
  have exists_homogeneous_specialization : m ≤ g := by have := hB.2.1; omega
  obtain ⟨n, R, u, h_loc_2025, hnR, h_arg_9559, h_arg_11548, hR, hu, blo_104, h_arg_4981⟩ := h_arg_10377 g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_majorant_1 hG g)
  have hg₂ : g ≤ G g + d := hg₁.trans (Nat.le_add_right _ _)
  obtain ⟨h_arg_1104, h_arg_13243, h_arg_11159⟩ := h_loc_9818 (G g + d) P T (Fin n) u (pair_bound_mono hg₂ h_loc_24806) hD
    (by rw [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono hg₂ (hu β i)) blo_104
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have h_le_5658 : G g + d ≤ G (G g + d) := (Nat.le_add_right _ 2).trans (add_two_le_majorant_1 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_loc_24806.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_loc_24806.1; have := add_two_le_majorant_1 hG g; omega
  have map_product_le_add_degree_1 : E.Inv_100 (G g + G (G g + d)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => alg_111 (by omega) (h_loc_24806.2.2.1 l)⟩
  have h_loc_15553 : subgroup_growth_condition (G g + G (G g + d)) E.y (h_loc_2025 ∪ h_arg_1104) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_arg_9559.1 h_arg_13243.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact alg_111 (by omega) (h_arg_9559.2 a ha)
    · exact alg_111 (by omega) (h_arg_13243.2 a ha)
  obtain ⟨h, h_loc_16671, log_height_linear_family, h_arg_12494⟩ := h_arg_10365 E _ (Fin (P.M + 1)) P.x (h_loc_2025 ∪ h_arg_1104) map_product_le_add_degree_1 P.integral_comparison_eq h_loc_15553
  by_cases hyh : aeval y h = 0
  · have h_loc_2252 : g ≤ G (G g + G (G g + d)) :=
      (hg₁.trans (Nat.le_add_right _ _)).trans ((Nat.le_add_right _ 2).trans (add_two_le_majorant_1 hG _))
    obtain ⟨H, h_ne_zero_173, h_le_2196, h_loc_9833⟩ := h_loc_2020.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g + d)))
      (Fin (P.M + 1)) P.x T h rfl (fun l => alg_111 h_loc_2252 (h_loc_24806.2.2.1 l)) h_loc_16671 log_height_linear_family
    exact Or.inl ⟨H, h_ne_zero_173, effective_form_bound_mono hb2 h_le_2196, h_loc_9833 F y hy hyh⟩
  obtain ⟨z, h_loc_22566, hzx⟩ := h_arg_12494 F y hy hyh
  have com_102 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_arg_11159 F z (Nat.le_add_left _ _) (fun a ha => h_loc_22566 a (Finset.mem_union_right _ ha))
    with hE | h_mem_2241
  · refine Or.inl (exceptional_mono_1 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_loc_7022, h_loc_19454, h_ne_zero_105, local_derivative, h_arg_5162, h_loc_12512⟩ :=
    h_arg_4981 F z (fun a ha => h_loc_22566 a (Finset.mem_union_left _ ha))
  rw [com_102] at h_loc_12512 h_ne_zero_105
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := arithmetic_degree_estimate_1 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ local_derivative h_arg_5162
    hR hfz hy0 h_loc_7022 h_loc_19454 ((projective_height_formula_and_nonneg P F y).2.2 h_ne_zero_105) h_loc_12512
  have hmem : ∀ i, f i ∈ z.A := fun i => h_loc_22566 _ (Finset.mem_union_left _ (h_arg_11548 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_of_proportional hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := specialize_mv_polynomial z P.x hxA (p i)
    have hj := specialize_mv_polynomial z P.x hxA (p j)
    rw [com_102] at hi hj
    rw [← hi.2, ← hj.2, ← residue_congr_mul z hi.1 (hmem j), ← residue_congr_mul z hj.1 (hmem i), hK]
  have h_loc_6799 : ∑ l : Fin m, adelic_height (fun a => z.val (P.der_117 (u a)))
      (fun a i => z.val (u a i)) (local_derivative l) (h_arg_5162 l) ≤
        m * ((1 / ((G g + d : ℕ) + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| +
          (G (G g + d) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => h_mem_2241 (local_derivative l) (h_arg_5162 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, com_102] at this
    exact_mod_cast this
  rw [(projective_height_formula_and_nonneg P F y).1]
  exact logarithmic_estimate_10 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR
    (by positivity) hpf hS h_loc_6799 (h_loc_15306 m exists_homogeneous_specialization) (by exact_mod_cast h_mem_2364 m R exists_homogeneous_specialization (by omega))

end w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
