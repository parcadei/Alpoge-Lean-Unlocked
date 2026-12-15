import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open MvPolynomial NumberField Module Matrix Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open Fintype (card)

private theorem quadratic_le_valuation_exponent (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ valuation_exponent_bound 0 (polynomial_size_bound_4 a β) := by
  have exh_100 : Nat.log 2 (polynomial_size_bound_4 a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold polynomial_size_bound_4
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold valuation_exponent_bound
  rw [exh_100]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem linear_independent_rows_of_rat_cast {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp

theorem number_field_polynomial_bound_117 : complementary_minor_base_change_condition := by
  intro hreg hsum ring_hom_ext_of_surjective_mod com_102 F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph blo_104 hs hγ h_loc_18930 h_le_2285 hc hτ hU hli f₀
  have integral_polynomial_data_1 := quadratic_le_valuation_exponent a β
  set S := valuation_exponent_bound 0 (polynomial_size_bound_4 a β)
  have h_le_13 : quadratic_growth_sequence a β = S ^ 4 := rfl
  set A := quadratic_growth_sequence a β
  have hSA : S ≤ A := by rw [h_le_13]; exact Nat.le_self_pow (by norm_num) S
  have h_le_7288 : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [h_le_13]; ring
  have h_le_1562 : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := h_le_2285.1
  have hX : 2 ≤ X := h_le_2285.2.2.1
  have h_mem_998 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    h_le_1562.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have special_linear : S ≤ size L :=
    hSA.trans (h_loc_18930.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have h_loc_18716 : ∀ l, projective_point_field_condition X (size L) (τ l) := by
    intro l
    obtain ⟨exists_weighted_homogeneous_monic_relation, hnorm⟩ := hτ l
    exact ⟨exists_weighted_homogeneous_monic_relation.trans special_linear, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) special_linear))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have h_loc_6073 : ∀ l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA h_loc_18930 hX h_mem_998 (fun k => (hc k).1) (h_loc_18716 l)
  have h_loc_1270 : ∀ l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + submodule_dimension_bound_of_span A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (h_loc_6073 l)
  obtain ⟨h_ne_126, hrows⟩ := ring_hom_ext_of_surjective_mod hreg ℚ F 𝒢 𝒢' ε A X (L + submodule_dimension_bound_of_span A 1) (Fin N) f₀ h_le_2285 h_loc_6073
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (com_102 ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have height_cons_one_le_sum : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (com_102 ℚ 𝒢 _ c (τ l) hmem).2.1
  have h_loc_17555 : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, h_ne_126 l, eq_ratCast]
  have h_linIndep_12 : 𝒢'.exists_complementary_rank_minor (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.exists_complementary_rank_minor 𝒢.D f₀).map Rat.cast := by
    have h_loc_24996 : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [h_loc_24996, hrows]
    ext i l
    simp [eq_ratCast]
  have eva_108 : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [h_loc_17555 l, h, Rat.cast_zero])
  have h_le_7439 : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [h_le_13]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) blo_104 h_le_7439 hnum
  have h_le_2133 : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [height_cons_one_le_sum l]
      _ ≤ A * J := hH
  rw [h_linIndep_12] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact h_le_7439.trans h_le_7288, fun l => ⟨h_loc_1270 l, eva_108 l⟩⟩, h_le_2133⟩,
    linear_independent_rows_of_rat_cast _ hli, h_loc_17555, h_linIndep_12⟩

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
