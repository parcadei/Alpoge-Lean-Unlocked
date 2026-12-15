import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_weight_product : bounded_embedding_set_of_rank_conditions := by
  intro hS hA hR hO hK hC L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_le_8549, h_arg_5286, -, -⟩ := hS L S
  obtain ⟨-, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, -⟩ := hK L S G e ζ lam D
  have hf : ∀ β ∈ S.level_seven_fiber_relations, S.nonproportional_of_distinct_unit_residues (S.nonproportional_of_distinct_unit_residues β) = β ∧ S.nonproportional_of_distinct_unit_residues β ∈ S.level_seven_fiber_relations := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_arg_5286 D.submodule_valuation_law β hn).2 hβ
    ⟨(h_le_8549 β hn h.1).2.2.1, h.2⟩
  have hfix : ∀ β : S.monodromy_comparison_condition, G.bou_100 β.1 → G.π β = β := fun β h => by
    have := h.2.2 β.2
    rwa [((hA L _ (S.X β.1)).1 β.2).1] at this
  have hΛ : 0 < lam β + lam (S.nonproportional_of_distinct_unit_residues β) := Nat.add_pos_left (D.len β (mem_filter.1 hβ).1).1 _
  have he : (0 : ℝ) < e := by exact_mod_cast D.pos
  obtain ⟨c1, -⟩ := hC L S G e ζ lam D β hβ
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · have := c1 1 1 1 (hfix β h1) h1 h2
    rw [((hA L _ (S.X _)).1 _).2, ((hA L _ (S.X _)).1 _).2, one_mul, one_mul] at this
    rw [exists_monic_annihilator_of_commute, one_le_div he]
    exact_mod_cast Nat.le_of_dvd hΛ (D.prim.dvd_of_pow_eq_one _ this.symm)
  · rw [← (hf _ ((mul_106 β).2.2 hβ)).1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ, hfix _ h, (hf β hβ).1]
  · have h0 : (G.π ^ 2) β = β ∧ (G.π ^ 2) (S.nonproportional_of_distinct_unit_residues β) = S.nonproportional_of_distinct_unit_residues β := by
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ]
      by_cases h3 : G.π β = β
      · rw [h3, h3, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ, h3]
        exact ⟨rfl, rfl⟩
      · have h4 : G.π β = S.nonproportional_of_distinct_unit_residues β := by_contra fun h4 => h (mem_filter.2 ⟨hβ, h3, h4⟩)
        rw [h4, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ, h4, (hf β hβ).1, h4]
        exact ⟨rfl, rfl⟩
    have one : ∀ γ ∈ S.level_seven_fiber_relations, (G.π ^ 2) γ = γ → (G.bou_100 γ.1 ∨ S.d γ.1 < 5000) →
        ∃ φ n, G.EtaleSolution 2 γ.1 φ ∧ 0 < n ∧ n ≤ 80000 ∧ eventually_exists_algebraic_model φ γ.2 ^ n = 1 := fun γ hγ h5 abv_100 => by
      obtain ⟨φ, hφ⟩ := scaled_product_le_scaled_sq 2 γ.1 (by rw [← (shifted_commutator_sandwich_eq_zero 2 γ).1, h5])
      have hp := (connected_invariant_open_comparison 2 _ φ hφ).2.2 (mem_filter.1 hγ).2
      have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, D.pos, hp.pow⟩
      have ha : arithmeticAction_1 φ γ.2 = γ.2 := by
        have := (hφ.2.2 γ.2).symm.trans h5
        obtain ⟨i, P⟩ := γ
        simpa using this
      refine ⟨φ, orderOf φ, hφ, hfin.orderOf_pos, ?_, (hR L _ φ _ hfin ha).pow_eq_one⟩
      rcases abv_100 with abv_100 | abv_100
      · rw [← (connected_invariant_open_comparison 2 _ φ hφ).1 _ ((connected_invariant_open_comparison 1 _ 1 abv_100).2.1 2), one_pow, orderOf_one]
        norm_num
      · have : orderOf φ ≤ 16 * (S.d γ.1).toNat := hO L _ _ _ φ e ζ _ _ hp
        omega
    obtain ⟨φ, n, a1, a2, a3, le_one_sub_inv_mul⟩ := one β hβ h0.1 h1
    obtain ⟨φ', n', evr_100, blm_100, def_100, par_102⟩ := one _ (hf β hβ).2 h0.2 h2
    have h7 : ζ ^ (2 * (lam β + lam (S.nonproportional_of_distinct_unit_residues β)) * (n * n')) = 1 := by
      rw [pow_mul, ← c1 2 φ φ' h0.1 a1 evr_100, mul_pow, pow_mul, le_one_sub_inv_mul, mul_comm n, pow_mul, par_102]
      simp
    have h_loc_9582 := Nat.le_of_dvd (by positivity) (D.prim.dvd_of_pow_eq_one _ h7)
    have h_loc_102 : e ≤ (lam β + lam (S.nonproportional_of_distinct_unit_residues β)) * 10 ^ 11 := by
      have := Nat.mul_le_mul_left (2 * (lam β + lam (S.nonproportional_of_distinct_unit_residues β))) (Nat.mul_le_mul a3 def_100)
      omega
    rw [exists_monic_annihilator_of_commute, div_le_div_iff₀ (by norm_num) he, one_mul]
    exact_mod_cast h_loc_102

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
