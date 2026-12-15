module
public import P.FourierCoefficientEqZeroOfNotTriangula_M21756
public import P.TriangularWeightAdd_M80273
public import P.TriangularWeightAdd_M68474

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex

variable {g M : ℕ}

private theorem abs_entry_le_triangular_weight_1 {m : upper_triangular_indices g → ℤ} (hm : triangular_exponent_condition m) (p : upper_triangular_indices g) :
    |m p| ≤ triangular_index_weight_1 m := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index j) := fun j => by
    have h := hm (diagonal_index j)
    change 2 * |m (diagonal_index j)| ≤ m (diagonal_index j) + m (diagonal_index j) at h
    linarith [abs_nonneg (m (diagonal_index j)), le_abs_self (m (diagonal_index j))]
  have hle : ∀ j, m (diagonal_index j) ≤ triangular_index_weight_1 m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonal_index k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem triangular_weight_add (m m' : upper_triangular_indices g → ℤ) :
    triangular_index_weight_1 (m + m') = triangular_index_weight_1 m + triangular_index_weight_1 m' := by
  simp [triangular_index_weight_1, Finset.sum_add_distrib]

private theorem theta_summand_add_1 (d d' : ℕ) (m m' : upper_triangular_indices g → ℤ) (x : polynomial_grid g → ℂ) :
    theta_exponential_summand M (d + d') (m + m') x = theta_exponential_summand M d m x * theta_exponential_summand M d' m' x := by
  simp only [theta_exponential_summand, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem triangular_exponent_sub (hM : 0 < M) {F G : polynomial_index_space_1 g} {d d' : ℕ} (hF : defined_over_with_bound ⊤ M F)
    (hG : defined_over_with_bound ⊤ M G) (h_loc_10630 : period_degree_condition d F) (h_le_3399 : period_degree_condition d' G) (m : upper_triangular_indices g → ℤ)
    (s : Finset (upper_triangular_indices g → ℤ))
    (hs : ∀ m₁, triangular_exponent_condition m₁ → triangular_exponent_condition (m - m₁) → m₁ ∈ s) :
    fourier_coefficient_linear_map M (d + d') m (F * G) = ∑ m₁ ∈ s, fourier_coefficient_linear_map M d m₁ F * fourier_coefficient_linear_map M d' (m - m₁) G := by
  let T : Set ((ℕ × (upper_triangular_indices g → ℤ)) × (ℕ × (upper_triangular_indices g → ℤ))) :=
    {p | triangular_exponent_condition p.1.2 ∧ triangular_exponent_condition p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ triangular_index_weight_1 (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have height_bound_scaled_monomial := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : upper_triangular_indices g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((height_bound_scaled_monomial.prod height_bound_scaled_monomial).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := triangular_index_weight_nonneg h₁
    have t₂ := triangular_index_weight_nonneg h₂
    rw [triangular_weight_add] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((abs_entry_le_triangular_weight_1 h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((abs_entry_le_triangular_weight_1 h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : complex_coordinate_domain g,
      HasSum (fun i : T => fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * fourier_coefficient_linear_map M i.1.2.1 i.1.2.2 G *
        theta_exponential_summand M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * fourier_coefficient_linear_map M i.1.2.1 i.1.2.2 G *
        theta_exponential_summand M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨h_ne_zero_818, hFn⟩ := hF.theta_series_derivative_summable hM x
    obtain ⟨h_ne_zero_1114, h_le_7775⟩ := hG.theta_series_derivative_summable hM x
    let arithmetic_parameter_bound_3 : ℕ × (upper_triangular_indices g → ℤ) → ℂ := fun q => fourier_coefficient_linear_map M q.1 q.2 F * theta_exponential_summand M q.1 q.2 x.1
    let polynomial_coordinate_error : ℕ × (upper_triangular_indices g → ℤ) → ℂ := fun q => fourier_coefficient_linear_map M q.1 q.2 G * theta_exponential_summand M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (upper_triangular_indices g → ℤ)) × (ℕ × (upper_triangular_indices g → ℤ)) => arithmetic_parameter_bound_3 p.1 * polynomial_coordinate_error p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := arithmetic_parameter_bound_3) (g := polynomial_coordinate_error) h_ne_zero_818 h_ne_zero_1114 (summable_mul_of_summable_norm (f := arithmetic_parameter_bound_3) (g := polynomial_coordinate_error) hFn h_le_7775)
    have hnorm : Summable fun p : (ℕ × (upper_triangular_indices g → ℤ)) × (ℕ × (upper_triangular_indices g → ℤ)) => ‖arithmetic_parameter_bound_3 p.1 * polynomial_coordinate_error p.2‖ :=
      Summable.mul_norm (f := arithmetic_parameter_bound_3) (g := polynomial_coordinate_error) hFn h_le_7775
    have hsupp : Function.support
        (fun p : (ℕ × (upper_triangular_indices g → ℤ)) × (ℕ × (upper_triangular_indices g → ℤ)) => arithmetic_parameter_bound_3 p.1 * polynomial_coordinate_error p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change fourier_coefficient_linear_map M p.1.1 p.1.2 F * theta_exponential_summand M p.1.1 p.1.2 x.1 * polynomial_coordinate_error p.2 = 0
        rw [hF.fourier_coefficient_eq_zero_of_not_triangular hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change arithmetic_parameter_bound_3 p.1 * (fourier_coefficient_linear_map M p.2.1 p.2.2 G * theta_exponential_summand M p.2.1 p.2.2 x.1) = 0
        rw [hG.fourier_coefficient_eq_zero_of_not_triangular hM _ h, zero_mul, mul_zero]
    have h_loc_5629 : ∀ i : T, fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * fourier_coefficient_linear_map M i.1.2.1 i.1.2.2 G *
        theta_exponential_summand M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = arithmetic_parameter_bound_3 i.1.1 * polynomial_coordinate_error i.1.2 := by
      intro i
      simp only [arithmetic_parameter_bound_3, polynomial_coordinate_error]
      rw [theta_summand_add_1]
      ring
    have wed_100 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [h_loc_5629, wed_100]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [period_series_of_locally_finite_weights (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (upper_triangular_indices g → ℤ)) × (ℕ × (upper_triangular_indices g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      fourier_coefficient_linear_map M p.1.1 p.1.2 F * fourier_coefficient_linear_map M p.2.1 p.2.2 G else 0
  have h_subset_148 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.fourier_coefficient_eq_zero_of_not_triangular hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.fourier_coefficient_eq_zero_of_not_triangular hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : triangular_exponent_condition m₁
          · by_cases a₂ : triangular_exponent_condition m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.fourier_coefficient_eq_zero_of_not_triangular hM _ a₂, mul_zero]
          · rw [hF.fourier_coefficient_eq_zero_of_not_triangular hM _ a₁, zero_mul]
        · rw [fourier_coeff_zero_of_degree_ne hM hG h_le_3399 h₂, mul_zero]
      · rw [fourier_coeff_zero_of_degree_ne hM hF h_loc_10630 h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          fourier_coefficient_linear_map M i.1.1.1 i.1.1.2 F * fourier_coefficient_linear_map M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset h_subset_148
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end w_arith.AbelianHeights_1.RankOneRootRelations
