module
public import P.PairedIntegralsEqDiagonal_M72369
public import P.Jump_M35996
public import P.IntegralExtensionPrinciple_M51805
public import P.DedekindPolynomialProperty_M16771
public import P.EffectiveFormBoundMono_M13607

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds
open w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation

private theorem section_iterate_bounds {G G₁ H G' : ℕ → ℕ} (hA : PadicSectionData G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem cast_le_of_iterate_bound {G G₁ H G' : ℕ → ℕ} (hA : PadicSectionData G G₁ H G') {X : AnalyticLocalSection} {g : ℕ} {J : ℝ}
    (hd : X.Wro_100 G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', h_loc_11949, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (section_iterate_bounds hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.iterate_le_size_add_mul le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans h_loc_11949.1

private theorem rank_le_of_separated_basis_1 (X : AnalyticLocalSection) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (wed_100 : X.SeparatedBasisData g v) :
    r ≤ X.s := by
  classical
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion.dedekind_polynomial_property_1 w_arith.V.FieldExtensionData.integral_extension_principle).1
  have h_loc_16134 : w_arith.V.FieldExtensionData.derivation_coordinate_condition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hlo_136 : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad X.K X.κ X.s X.T X.D X.basis h_loc_16134 (v a) (wed_100.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v wed_100.2.1 _ (by rintro _ ⟨a, rfl⟩; exact hlo_136 a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem degree_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.weight_lt_of_boundary_bound g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.mat_101 a₂ (hG.mat_101 a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.lev_100 a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.apply_le_iterate_succ a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.apply_le_iterate_succ a₅
  exact ⟨a₃, a₄, a₅, hG.mat_101 (hG.up a₄ (by norm_num)) a₆⟩

private theorem midpoint_representative_identity (g : ℕ) {J : ℝ} (blo_104 : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h blo_104]

theorem number_field_submodule_criterion_1 : field_model_condition_1 := by
  intro mono n G G₁ H G' hA values eval_zero_or_eventually_ne_zero exceptional_mono_genus complex_matrix_reduction_consequences space step below X E Φ r g v J hr hle_126 hΦ wed_100
  have hG : Num_100 G := hA.1.1
  have hH : Num_100 H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (section_iterate_bounds hA le_rfl hi).2.2
  have blo_104 : 0 ≤ J := by
    obtain ⟨-, -, g', -, h_loc_11949, -⟩ := hle_126
    exact AnalyticLocalSection.negligible_height_bound_nonneg X h_loc_11949
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) hle_126) hΦ wed_100
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, h_loc_19190, b₆⟩ := degree_cost_le_iterate hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have h_le_4731 : g ≤ g₂ := by rw [hg₂]; nlinarith
  have h_le_3183 : g₂ ≤ g₃ := (hG.weight_lt_of_boundary_bound g₂).le
  have h_le_877 : g ≤ g₃ := h_le_4731.trans h_le_3183
  have h_loc_24625 : X.ArithmeticScaleConditions g₂ (G g₂) J :=
    AnalyticLocalSection.iterated_growth_comparison X mono values hG (k := 3) h_le_4731 b₃ (fun b _ => hGG' _ (by norm_num) b) hle_126
  have h_loc_11119 : X.ArithmeticScaleConditions g₃ (G g₃) J :=
    AnalyticLocalSection.iterated_growth_comparison X mono values hG (k := 4) h_le_877 h_loc_19190 (fun b _ => hGG' _ (by norm_num) b) hle_126
  have h_loc_18751 : X.Wro_100 H g₃ J := by
    refine mono H G' X g g₃ 1 J hH h_le_877 (by simpa using (section_iterate_bounds hA h_loc_19190 (by norm_num)).1) ?_ hle_126
    intro b _
    exact (hH.iterate_le_size_add_mul (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have h_loc_10183 : X.Wro_100 G g₃ J :=
    mono G G' X g g₃ 4 J hG h_le_877 h_loc_19190 (fun b _ => hGG' _ (by norm_num) b) hle_126
  have h_loc_21209 : r ≤ g := by
    have h := hle_126.1.card_le
    have := rank_le_of_separated_basis_1 X wed_100.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have h_loc_17460 : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast cast_le_of_iterate_bound hA hle_126 b₆ (by norm_num)
  have h_le_5782 : (2 * g + 5) * u ≤ J / (g + 1) := midpoint_representative_identity g blo_104
  have h_loc_21548 : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left blo_104 hp₂ (by exact_mod_cast Nat.succ_le_succ h_le_3183)
  have hint : X.genus_indexed_derivation_family_condition (G g₂) v := by
    refine complex_matrix_reduction_consequences X E Φ r g₂ v J h_loc_24625 (AnalyticLocalSection.prime_power_fiber_scaling_mono X hΦ h_le_4731) (AnalyticLocalSection.derivation_family_condition_mono X wed_100 h_le_4731) ?_
    intro Φ' h_analytic_55 hsub
    rcases eval_zero_or_eventually_ne_zero X E Φ' r g₃ v (-2 * u) J h_loc_11119 h_analytic_55 (AnalyticLocalSection.separated_basis_data_mono X wed_100.1 h_le_877) with complex_function_pairing | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self blo_104 (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.add_two_le_majorant_1 g₂)
        nlinarith
      obtain ⟨X', h_arg_899, r', g₁, v', hr', hg₁, h_lt_575, h_arg_13067, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J h_loc_18751 h_analytic_55 (AnalyticLocalSection.derivation_family_condition_mono X wed_100 h_le_877) hΛ complex_function_pairing
      have h₁ := below X' E h_arg_899 r' g₁ v' J hr' h_lt_575 h_arg_13067 hv'
      have h₂ := exceptional_mono_genus X E Φ Φ' r g₃ v J h_loc_11119 (AnalyticLocalSection.prime_power_fiber_scaling_mono X hΦ h_le_877) h_analytic_55 hsub
        (AnalyticLocalSection.separated_basis_data_mono X wed_100.1 h_le_877)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast h_loc_21209
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left blo_104 (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact AnalyticLocalSection.derivation_bound_condition_mono X hbasis (by linarith)
  have h := space X E Φ r g₃ v J h_loc_10183 (AnalyticLocalSection.prime_power_fiber_scaling_mono X hΦ h_le_877) (AnalyticLocalSection.separated_basis_data_mono X wed_100.1 h_le_877) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left blo_104 (by positivity) (by exact_mod_cast Nat.succ_le_succ h_le_877)
  linarith

end w_arith.V.EffectiveHeightBounds
