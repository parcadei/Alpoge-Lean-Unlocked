import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem wronskian_product_bounds_swap {L : Type} [Field L] (G : L[X][X]) (n : ℕ) : ∀ v, Wro_100 G n v → Wro_100 (swap G) n v := by
  induction n with
  | zero => exact fun v _ => wronskian_product_bounds_zero _ v
  | succ n ih =>
    intro v h
    rw [exists_wronskian_product_bounds] at h ⊢
    rw [Bivariate.swap_swap_apply]
    exact ⟨h.2.1, h.1, fun r hr => ih r (h.2.2.2 r hr), fun r hr => ih r (h.2.2.1 r hr)⟩

private theorem ev_mul_congr {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) {z : L × L} (hz : ev G z = 0) : ev H z = 0 := by
  obtain ⟨R, rfl⟩ := h
  unfold ev at hz ⊢
  rw [evalEval_mul, hz, zero_mul]

theorem field_condition_of_matrix_valuation : exists_reverse_compatibility_same_weight → absolute_value_bound_condition → exists_small_irreducible_factor_set_1 → decode_assignment → valuation_exponent_multiple_of_eight → type_a_root_number_field_polynomial_condition := by
  intro number_field_condition_25 field_condition_7 polynomial_reduction_of_finite_count e1 differential_control_of_integrality K L _ _ _ _ S EvenAutomorphicFunctionConditions h_loc_2794
  have one : ∀ (S : ResidueDerivationData K L) (EvenAutomorphicFunctionConditions characteristic_locus : L[X][X]), S.EventualResidueModel EvenAutomorphicFunctionConditions → S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus → degree_of_var_sub_const_le_one characteristic_locus = 1 := by
    intro S EvenAutomorphicFunctionConditions characteristic_locus hp hh
    obtain ⟨ρ, hρ⟩ := e1 K L S EvenAutomorphicFunctionConditions characteristic_locus hp.1 hh
    by_contra h
    exact differential_control_of_integrality K L S EvenAutomorphicFunctionConditions characteristic_locus characteristic_locus ρ ρ ⟨hp, hh, hh, hρ, hρ, le_rfl, (mul_comm _ _).le, fun h' => h h'.1⟩
  have ope_100 := fun G : L[X][X] => field_condition_7 L S.P.m S.P.m 0 0 G 0
  have eval_eq_sum_of_degree_cover : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (ope_100 G).2.2.2.2.2.2.1 (x, y)
  obtain ⟨Λ', hΛ⟩ := number_field_condition_25 K L S.s S.s' S.P.p₀ S.Λ
  let S' : ResidueDerivationData K L := ⟨S.P, S.U, S.s', S.s, Λ', S.A', S.A, S.X, S.t, S.hD, S.hU, hΛ ▸ S.hwt, S.hX, S.fits', S.val_111⟩
  have h_loc_14470 : S'.EventualResidueModel (swap EvenAutomorphicFunctionConditions) :=
    ⟨⟨by simpa using h_loc_2794.1.1, (ope_100 EvenAutomorphicFunctionConditions).2.2.2.1.1 h_loc_2794.1.2.1, fun x hx =>
      ⟨(eval_eq_sum_of_degree_cover EvenAutomorphicFunctionConditions _ _).trans (h_loc_2794.1.2.2 x hx).1, (eval_eq_sum_of_degree_cover EvenAutomorphicFunctionConditions _ _).trans (h_loc_2794.1.2.2 x hx).2⟩⟩,
      fun x hx => ⟨wronskian_product_bounds_swap _ _ _ (h_loc_2794.2 x hx).2, wronskian_product_bounds_swap _ _ _ (h_loc_2794.2 x hx).1⟩⟩
  have one' : ∀ characteristic_locus, S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus → bivariate_degree_1 characteristic_locus = 1 := by
    intro characteristic_locus hh
    rw [← (ope_100 characteristic_locus).2.2.2.2.2.2.2.1]
    refine one S' (swap EvenAutomorphicFunctionConditions) (swap characteristic_locus) h_loc_14470 ⟨(ope_100 characteristic_locus).2.2.2.2.2.2.2.2.2.1 _ hh.1, _root_.map_dvd swap hh.2.1, ?_⟩
    refine hh.2.2.trans_le (card_le_card fun x hx => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (eval_eq_sum_of_degree_cover characteristic_locus _ _).trans (mem_filter.1 hx).2⟩
  have assoc : ∀ O₁ O₂, S.modular_subgroup_condition EvenAutomorphicFunctionConditions O₁ → S.modular_subgroup_condition EvenAutomorphicFunctionConditions O₂ → Associated O₁ O₂ := by
    intro O₁ O₂ h₁ h₂
    obtain ⟨ρ₁, r₁⟩ := e1 K L S EvenAutomorphicFunctionConditions O₁ h_loc_2794.1 h₁
    obtain ⟨ρ₂, r₂⟩ := e1 K L S EvenAutomorphicFunctionConditions O₂ h_loc_2794.1 h₂
    have a₁ := one S EvenAutomorphicFunctionConditions O₁ h_loc_2794 h₁
    have a₂ := one S EvenAutomorphicFunctionConditions O₂ h_loc_2794 h₂
    have b₁ := one' O₁ h₁
    have b₂ := one' O₂ h₂
    by_contra h
    rcases le_total ρ₁ ρ₂ with r | r
    · exact differential_control_of_integrality K L S EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂ ⟨h_loc_2794, h₁, h₂, r₁, r₂, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2⟩
    · exact differential_control_of_integrality K L S EvenAutomorphicFunctionConditions O₂ O₁ ρ₂ ρ₁ ⟨h_loc_2794, h₂, h₁, r₂, r₁, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2.symm⟩
  obtain ⟨F, hF, cover, hfac⟩ := (polynomial_reduction_of_finite_count L S.P.m EvenAutomorphicFunctionConditions h_loc_2794.1.1 h_loc_2794.1.2.1).1
  have hm := S.P.thr_100
  have hN : S.P.m ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
    omega
  have lattice_height_data_2 : ((F.filter fun characteristic_locus => ¬ S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus).biUnion S.on).card ≤ 2 * S.P.m * S.P.N := by
    refine (card_biUnion_le_card_mul _ _ S.P.N fun characteristic_locus hO => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hF))
    obtain ⟨hO, hn⟩ := mem_filter.1 hO
    by_contra hc
    push Not at hc
    have inj : Function.Injective S.coefficient_bound_of_algebraic_independence := fun a b h => S.s.injective (congrArg Prod.fst h)
    refine hn ⟨(hfac characteristic_locus hO).2 ((S.on characteristic_locus).image S.coefficient_bound_of_algebraic_independence) ?_ ?_ ?_ ?_, (hfac characteristic_locus hO).1, hc⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s.injective h]
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s'.injective h]
    · rw [card_image_of_injective _ inj]; omega
  have lie_102 : ∀ X' : Finset K, (∀ characteristic_locus, S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus → S.on characteristic_locus ⊆ X') → S.X.card ≤ X'.card + 2 * S.P.m * S.P.N := by
    intro X' h
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le X' _).trans (Nat.add_le_add_left lattice_height_data_2 _))
    obtain ⟨characteristic_locus, hO, hz⟩ := cover _ (h_loc_2794.1.2.2 x hx).1
    have hon : x ∈ S.on characteristic_locus := mem_filter.2 ⟨hx, hz⟩
    by_cases hh : S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus
    · exact mem_union_left _ (h characteristic_locus hh hon)
    · exact mem_union_right _ (mem_biUnion.2 ⟨characteristic_locus, mem_filter.2 ⟨hO, hh⟩, hon⟩)
  by_cases hex : ∃ characteristic_locus, S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus
  · obtain ⟨characteristic_locus, hO⟩ := hex
    obtain ⟨lift_radius, dX⟩ := (field_condition_7 L 1 1 0 0 characteristic_locus 0).2.2.2.2.2.1.1 ⟨(one S EvenAutomorphicFunctionConditions characteristic_locus h_loc_2794 hO).le, (one' characteristic_locus hO).le⟩
    have e : characteristic_locus = C (C ((characteristic_locus.coeff 1).coeff 1) * X + C ((characteristic_locus.coeff 1).coeff 0)) * X +
        C (C ((characteristic_locus.coeff 0).coeff 1) * X + C ((characteristic_locus.coeff 0).coeff 0)) := by
      rw [← eq_X_add_C_of_natDegree_le_one (dX 1), ← eq_X_add_C_of_natDegree_le_one (dX 0)]
      exact eq_X_add_C_of_natDegree_le_one lift_radius
    refine ⟨(characteristic_locus.coeff 1).coeff 1, (characteristic_locus.coeff 0).coeff 1, (characteristic_locus.coeff 1).coeff 0, (characteristic_locus.coeff 0).coeff 0, ?_, S.on characteristic_locus,
      filter_subset _ _, lie_102 _ fun O h x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,
        ev_mul_congr (assoc O characteristic_locus h hO).dvd (mem_filter.1 hx).2⟩, fun x hx => ?_⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rw [h₁, h₂, h₃, h₄] at e
      exact hO.1.1.ne_zero (by simpa using e)
    · have h := (mem_filter.1 hx).2
      rw [e] at h
      simp only [ev, ResidueDerivationData.coefficient_bound_of_algebraic_independence, evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul, eval_C,
        eval_X] at h
      linear_combination h
  · exact ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, lie_102 _ fun O h => absurd ⟨O, h⟩ hex,
      fun x hx => absurd hx (notMem_empty x)⟩

end NumberFieldPolynomials_1.RationalBoxApproximation
