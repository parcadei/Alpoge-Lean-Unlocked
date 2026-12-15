module
public import P.IsDedekindBound_M41487

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

variable {F : Type} [Field F] [NumberField F]

private theorem finite_poles_or_root_congruences (R : Finset F) {x : F} (hx : x ∉ R) :
    {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1}.Finite := by
  have hρ : ∀ ρ ∈ (R : Set F),
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (x - ρ) < 1}.Finite := by
    intro ρ hρ
    have eva_108 : x - ρ ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hρ)
    refine (HeightOneSpectrum.Support.finite (𝓞 F) (x - ρ)⁻¹).subset fun v wed_100 => ?_
    change 1 < v.valuation F (x - ρ)⁻¹
    rwa [Valuation.one_lt_val_iff _ (inv_ne_zero eva_108), inv_inv]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (R.finite_toSet.biUnion hρ)).subset ?_
  rintro v (wed_100 | ⟨ρ, hρ, wed_100⟩)
  · exact Or.inl wed_100
  · exact Or.inr (Set.mem_biUnion hρ wed_100)

private theorem exists_close_root_of_prod_lt_one (R : Finset F) (x : F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) :
    ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
  by_contra! hle
  simp only [eval_prod, eval_sub, eval_X, eval_C, map_prod] at h
  exact h.not_ge (Finset.one_le_prod hle)

private theorem product_height_le_root_weight (R : Finset F) {x : F} (hx : x ∉ R) :
    polynomial_value_height_1 (∏ ρ ∈ R, (X - C ρ)) x ≤ finite_set_proximity R x := by
  classical
  have hB := finite_poles_or_root_congruences R hx
  have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
      (1 < v.valuation F x ∨ v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) →
        1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
    rintro v (h | h)
    · exact Or.inl h
    · exact Or.inr (exists_close_root_of_prod_lt_one R x v h)
  unfold polynomial_value_height_1 finite_set_proximity
  simp only [finsum_eq_if]
  refine div_le_div_of_nonneg_right (finsum_le_finsum ?_ ?_ fun v => ?_) (Nat.cast_nonneg _)
  · exact hB.subset fun v wed_100 => hsub v (by_contra fun h => wed_100 (ite_eq_right h))
  · exact hB.subset fun v wed_100 => by_contra fun h => wed_100 (ite_eq_right h)
  · split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hsub v h₁) h₂
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private theorem root_set_height_estimate {G : ℕ → ℕ} {g₀ g g₁ : ℕ} (height_bound_prod : uniform_local_condition)
    (h_loc_17868 : field_bound_from F G g₀) (hg : g₀ ≤ g) (hgg : g ≤ g₁) (hg₁ : 2 ^ g * (g + 1) ≤ g₁)
    (R : Finset F) (hcard : R.card ≤ g) (hR : ∀ ρ ∈ R, ht ρ ≤ g) {x : F} (hx : x ∉ R) :
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ finite_set_proximity R x + G g₁ := by
  have exists_weighted_homogeneous_monic_relation : (∏ ρ ∈ R, (X - C ρ)).natDegree = R.card := by
    rw [Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card, Finset.card_val]
  have hP : polynomial_growth_in_rational_combinations g₁ (∏ ρ ∈ R, (X - C ρ)) := by
    refine ⟨exists_weighted_homogeneous_monic_relation.le.trans (hcard.trans hgg), fun k => ?_⟩
    have hk := height_bound_prod F R.val g (Nat.cast_nonneg g) (fun r hr => hR r hr) k
    rw [← Finset.prod_eq_multiset_prod, Finset.card_val] at hk
    refine hk.trans ?_
    calc (2 : ℝ) ^ R.card * ((g : ℝ) + 1) ≤ 2 ^ g * ((g : ℝ) + 1) := by
          gcongr
          norm_num
      _ ≤ g₁ := by exact_mod_cast hg₁
  have hsep : (∏ ρ ∈ R, (X - C ρ)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have heval : (∏ ρ ∈ R, (X - C ρ)).eval x ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro ρ hρ
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact hx hρ
  have key := h_loc_17868 g₁ _ (hg.trans hgg) hP hsep x heval
  rw [exists_weighted_homogeneous_monic_relation] at key
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
  calc ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x
      ≤ ((R.card : ℝ) - 1 - 1 / ((g₁ : ℝ) + 1)) * ht x :=
        mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg_of_number_field x)
    _ ≤ polynomial_value_height_1 (∏ ρ ∈ R, (X - C ρ)) x + G g₁ := key
    _ ≤ finite_set_proximity R x + G g₁ := by
        have := product_height_le_root_weight R hx
        linarith

theorem dedekind_field_condition_49 : dedekind_family_condition := by
  intro G G' hG height_bound_prod F _ _ g₀ h_loc_17868 g R hg hcard hR x hx
  have hgg : g ≤ 2 ^ g * (g + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ g.succ_pos)
  have h₁ : g + 1 ≤ G^[1] g := hG.1.weight_lt_of_boundary_bound g
  have h₂ : 2 ^ g ≤ G^[1] g := hG.1.two_pow_succ_le_of_scale_separation (i := 0) le_rfl
  have h_le_422 : G (2 ^ g * (g + 1)) ≤ G' g := hG.le (hG.1.apply_le_iterate_succ (hG.1.mat_101 h₂ h₁)) (by norm_num)
  have := root_set_height_estimate height_bound_prod h_loc_17868 hg hgg le_rfl R hcard hR hx
  have hcast : (G (2 ^ g * (g + 1)) : ℝ) ≤ G' g := by exact_mod_cast h_le_422
  linarith

end Corollaries_1.NumberFieldPolynomials_4
