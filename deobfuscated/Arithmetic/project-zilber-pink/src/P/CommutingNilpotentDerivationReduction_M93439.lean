import P.ParameterFamilyControl_M62577

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.RelativeForm_1 (EtaleSolution height_1 matrix_vector_height_condition)
open AbcStatement_1 (ht)
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound (add_two_le_majorant_1 le_of_siegel_generator_step polynomial_size_bounds_mono_4)

private theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ w_arith.AllDegreesForm_1.logarithmic_field_height F := by
  unfold w_arith.AllDegreesForm_1.logarithmic_field_height w_arith.AllDegreesForm_1.log_discriminant
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem arithmetic_tuple_bound_mono {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : bounded_field_coordinates e R t) : bounded_field_coordinates e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem one_le_height_1 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ height_1 c := by
  unfold w_arith.RelativeForm_1.height_1
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_of_number_field (c k)]

theorem commuting_nilpotent_derivation_reduction : ParameterFamilyControl := by
  intro h_finite_24 hSE h_mem_603 h_loc_12512 _ hT analytic_condition_12 h_loc_15266 a G G' exists_square_parameter_configuration h_arg_10505 h_loc_8218 h_loc_8291 h_le_3214 F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize h_loc_14065
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hle_101 : 1 ≤ height_1 c₀ := one_le_height_1 c₀
  have he₀ : 0 ≤ w_arith.AllDegreesForm_1.logarithmic_field_height F := logarithmic_field_height_nonneg F
  have hgg : G g ≤ G' g := le_of_siegel_generator_step exists_square_parameter_configuration g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have h_loc_8616 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases h_arg_10505 F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize h_loc_14065 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_loc_18029, hc, com_102, hreg, h_loc_18213,
    hq, h_arg_11738, hlast⟩
  · refine Or.inr (Or.inl (arithmetic_tuple_bound_mono hgg ?_ hrel))
    exact (h_loc_12512 a G G' exists_square_parameter_configuration g (card σ) r 𝓛.s (height_1 c₀) _ 0 hs ha hle_101 he₀ le_rfl
      (mul_nonneg h_loc_8616 (mul_nonneg h_loc_8616 (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := add_two_le_majorant_1 exists_square_parameter_configuration.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, h_le_854, hY⟩ := h_loc_8291 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (polynomial_size_bounds_mono_4 𝒮 ρ h1 h_loc_18029)
  rcases hSE hT a G G' exists_square_parameter_configuration h_loc_8218 h_le_3214 F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' h_loc_18029 com_102 hreg h_loc_18213 hι h_le_854
      (fun S _ _ c z q t₀ h_loc_18741 hw => (hY S c).1 z q t₀ h_loc_18741 hw) with h_loc_16384 | hme_100
  · exact Or.inl h_loc_16384
  obtain ⟨E, _, _, _, specialized_y_eq_d, z, q, t₀, h_loc_18741, hw, exists_weighted_homogeneous_monic_relation, hcard, h_arg_2376, hzy, h_loc_14388⟩ :=
    h_mem_603 analytic_condition_12 F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι h_le_854 (fun S _ _ c y hy => (hY S c).2 y hy) hme_100
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field (c j)
  have h_le_7875 : S ≤ G g * (G g * height_1 c₀) := by
    calc S ≤ ∑ _j : γ, (G g * height_1 c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * height_1 c₀) := by simp
      _ ≤ G g * (G g * height_1 c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_18029.1) (mul_nonneg h_loc_8616 (by linarith))
  obtain ⟨h_arg_11195, h_arg_7299, h_le_4309⟩ := h_loc_12512 a G G' exists_square_parameter_configuration g (card σ) r 𝓛.s (height_1 c₀) _ S hs ha hle_101 he₀ hS0 h_le_7875
  have bra_100 : 1 ≤ IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) := by
    unfold IntegralPolynomialCoordinates.integrality_degree_bound_2
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast bra_100)
    nlinarith
  obtain ⟨z', h_arg_1388, h_loc_22273, h_arg_1396⟩ := h_loc_15266 F γ σ E 𝓛.s r (G (G g)) (nat_parameter_family_value G g (card σ) r 𝓛.s) 𝒮 ρ c _ specialized_y_eq_d
    z q t₀ h_loc_18741 hw (exists_weighted_homogeneous_monic_relation.trans (by unfold nat_parameter_family_value; omega)) (hcard.trans (by unfold nat_parameter_family_value; omega))
    (by unfold nat_parameter_family_value; omega) hh h_arg_2376 hzy h_loc_14388
  have h_le_7423 : 0 ≤ real_parameter_family_value G g (card σ) r 𝓛.s S (w_arith.AllDegreesForm_1.logarithmic_field_height F) := by
    unfold real_parameter_family_value
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ h_loc_18741 (real_parameter_family_value G g (card σ) r 𝓛.s S (w_arith.AllDegreesForm_1.logarithmic_field_height F)) h_arg_1388 hw.2.1
      h_loc_22273 with hrel | hlo_136
  · exact Or.inr (Or.inl (arithmetic_tuple_bound_mono hgg h_arg_7299 hrel))
  refine Or.inr (Or.inr ?_)
  exact h_finite_24 a G G' exists_square_parameter_configuration F γ σ r g 𝓛 c₀ x V A ha h_loc_14065 ρ hρ 𝒮 c t ϑ _ _ rfl h_loc_18029 h_le_7423 h_arg_11195
    (fun k => (hc k).trans h_le_4309) hreg h_loc_18213 hq h_arg_11738 z' h_arg_1388 hlo_136 (h_arg_1396 t ϑ hreg)

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
