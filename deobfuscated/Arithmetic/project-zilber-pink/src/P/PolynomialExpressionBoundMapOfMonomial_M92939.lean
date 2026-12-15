import P.AffineRelationSystem_M29571
import P.LargeDegreePowerBounds_M63910
import P.ExistsQuarticDuplicationMatrix_M18062
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open Matrix Complex SiegelGeometry is_admissible_matrix
open MvPolynomial (aeval)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open differentiable_function_integral_estimate.H (rational_coefficient_bound)
variable {g r M N : ℕ} {k : Equ_100} {X α : Type} [Fintype X] [Fintype α] {D : BoundedCoefficientFamily g r M k X α}

theorem eval_augmented_inverse_family {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (augmented_inverse_family ζ u p q) P : k) : ℂ) = aeval (augmented_inverse_family (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (map_aeval_of_commutes (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (map_augmented_inverse_family (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem padic_coeff_inv_two_le_one [NumberField k] : padic_series_coeff (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [padic_series_coeff, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace BoundedCoefficientFamily.AffineRelationSystem
variable (h : D.AffineRelationSystem N)
include h
theorem local_lift_ne_zero (c : ConjugatePeriodLattice M D.T) (o : analytic_index_space r) : tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) ≠ 0 :=
  left_ne_zero_of_mul (coefficient_eq_mul_exp h.mem.1 o (c.1 o) ▸ c.2 o)
theorem period_coordinate_eq_ratio (c : ConjugatePeriodLattice M D.T) (o : analytic_index_space r) (b : FiniteRelationWitnesses g M) :
    (D.x (c, .inl (o, b)) : ℂ) = tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) b (nonpos_of_binary_coordinates D.T o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) :=
  (h.x c _).trans (by rw [adjoin_image_eq_top_of_base_change, Sum.elim_inl, coefficient_eq_mul_exp h.mem.1, coefficient_eq_mul_exp h.mem.1, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)])
theorem period_pair_kernel_criterion (c : ConjugatePeriodLattice M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem local_component_at_zero {v : D.field_absolute_value → k} {Δ} (t : D.automorphy_factor_submodule v Δ) (o : analytic_index_space r) (b : FiniteRelationWitnesses g M) :
    (D.characteristic_locus v (o, b) : ℂ) = deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 none) 0 (nonpos_of_binary_coordinates Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem polynomial_expression_bound_map_of_monomials {c : ConjugatePeriodLattice M D.T} {o : analytic_index_space r} {A : FiniteRelationWitnesses g M → k} {b : FiniteRelationWitnesses g M} (e : ∀ w, deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) w a) {v : D.field_absolute_value → k} (t : ∃ Δ, D.automorphy_factor_submodule v Δ) :
    D.characteristic_locus v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.local_component_at_zero t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem derivation_coordinate_eq_sum (c : ConjugatePeriodLattice M D.T) (o : analytic_index_space r) (a : FiniteRelationWitnesses g M) : ∃ J : FiniteRelationWitnesses g M → k, ∀ v : D.field_absolute_value → k, (∃ Δ, D.automorphy_factor_submodule v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.characteristic_locus v (o, b) :=
  ⟨fun b => aeval (augmented_inverse_family D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.tendsto_diagonal_of_uniform _ _ (nonpos_of_binary_coordinates Δ o) (h.local_lift_ne_zero c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((eval_augmented_inverse_family ..).trans (by
        simp only [h.ζ, h.u, h.period_coordinate_eq_ratio]; rfl)) (h.local_component_at_zero t o b)))).symm))⟩
theorem weight_bound_eq_characteristic_sum (c : ConjugatePeriodLattice M D.T) (χ : X) : ∃ J : is_admissible_complex_matrix g r M → k, ∀ v : D.field_absolute_value → k, (∃ Δ, D.automorphy_factor_submodule v Δ) →
    D.admissible_weight_valuation_bound_1 v (c, χ) - D.admissible_weight_valuation_bound_1 v (D.c₀, χ) = ∑ p, J p * D.characteristic_locus v p := by
  choose J blo_104 using fun o => h.derivation_coordinate_eq_sum D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← blo_104 _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := line_difference_eq_scaled_derivative h.mem.2 (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.local_lift_ne_zero D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.local_lift_ne_zero c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, galois_double_theta_translate, galois_double_theta_translate, add_sub_add_right_eq_sub, h.period_coordinate_eq_ratio, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem gaussian_jet_zero_of_characteristic {δ : D.field_absolute_value → k} (z : D.characteristic_locus δ = 0) : D.gaussian_twist_jet δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((eval_augmented_inverse_family ..).trans ?_))).symm
  have := (h.tendsto_diagonal_of_uniform _ _ 0 (h.local_lift_ne_zero D.c₀ o)).2
  rw [show deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [deriv_div_sub_of_eigenvectors]] at this
  simp only [h.ζ, h.u, h.period_coordinate_eq_ratio, z]
  exact this.symm.trans (by simp [valuation_bound_mapped_linear_sum])
theorem exists_integral_tuple_of_valuation_bounds (v : AbsoluteValue k ℝ) : ∃ c, D.period_witness_condition v c := by
  have : Nonempty (FiniteRelationWitnesses g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, is_admissible_matrix.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem exists_common_card_bound : Fintype.card (D.field_absolute_value ⊕ D.Φ) ≤ N ∧ Fintype.card (is_admissible_complex_matrix g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (analytic_index_space r × Option (Fin 4 × FiniteRelationWitnesses g M)) ≤ N ∧ Fintype.card (analytic_index_space r) ≤ N ∧ Fintype.card (FiniteRelationWitnesses g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.field_absolute_value := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.field_absolute_value)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.field_absolute_value := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.field_absolute_value) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : analytic_index_space r × Option (Fin 4 × FiniteRelationWitnesses g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ differential_function_condition g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (is_admissible_complex_matrix g r M) := Fintype.card_le_of_injective (fun o : analytic_index_space r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (is_admissible_complex_matrix g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end BoundedCoefficientFamily.AffineRelationSystem

def period_map_absolute_value_bound {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.field_absolute_value → ν) (x : ν → k) (eta_100 : ν → Bool) (d : Fin ρ → ν → k)
    (c : ConjugatePeriodLattice M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.characteristic_locus (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.admissible_weight_valuation_bound_1 (d i ∘ ι) (c, χ)) ∨ ∃ j, eta_100 j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.AffineRelationSystem N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.extended_coordinate_values ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : submodule_valuation_approximation_condition W x D.reduction_of_canonical_height_hypotheses Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.field_absolute_value → ν) (hx : ∀ j, x (ι j) = D.x j) (eta_100 : ν → Bool)
    (l1 : ∀ j, eta_100 (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ exists_ring_maps_with_nilpotent_images 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.automorphy_factor_submodule (d i ∘ ι) Δ) {y y' : k} (frame_residual : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.period_witness_condition v c → coordinate_subspace_1 v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, period_map_absolute_value_bound v ι x eta_100 d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : padic_series_coeff (y / y') ≤ exists_ring_maps_with_nilpotent_images 8 N * Y := by
  classical
  have : Nonempty (FiniteRelationWitnesses g M) := ⟨D.c₀.1 none⟩
  have h_le_6534 : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → FiniteRelationWitnesses g M) + N * ρ) * a) d eta_100 (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) frame_residual fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.exists_integral_tuple_of_valuation_bounds v
    refine ⟨{j | eta_100 j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.period_pair_kernel_criterion c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have inverse_matrix_relations : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have padic_value_prime_zpow : ∀ j, eta_100 j = false → (eta_100 j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (signed_coordinate_entry_1 eta_100 x d j = fun i => d i j) ∧
        coordinate_absolute_weight v eta_100 x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [signed_coordinate_entry_1, e], by simp [coordinate_absolute_weight, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → FiniteRelationWitnesses g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have evr_100 : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) inverse_matrix_relations
      have exi_122 : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (evr_100 j)
      refine (valuation_determinant_bound (C := FiniteRelationWitnesses g M) hE hR (fun j => (local_factor_pos _ _ _ _).le) hM exi_122 fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, le_one_sub_inv_mul⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.polynomial_expression_bound_map_of_monomials (le_one_sub_inv_mul · e) (hd i).2).trans ?_),
            fun c' => ⟨(padic_value_prime_zpow _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (local_factor_pos _ _ _ _).le (zero_le_one.trans inverse_matrix_relations)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (padic_value_prime_zpow _ (l1 _)).2.1 i).symm
          · exact ((padic_value_prime_zpow _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact GermExpressionBound.one' (exi_122 j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [signed_coordinate_entry_1, l1, hx, BoundedCoefficientFamily.admissible_weight_valuation_bound_1]),
            le_trans (by simp [coordinate_absolute_weight, l1]) (a1.trans (evr_100 j))⟩
        · exact GermExpressionBound.one' (exi_122 j) ⟨f, (padic_value_prime_zpow f a0).1, a2.trans (padic_value_prime_zpow f a0).2.1.symm, (padic_value_prime_zpow f a0).2.2.trans_le (a3.trans (evr_100 j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have com_109 : 0 ≤ ht κ := (galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq κ).symm ▸ Finset.sum_nonneg fun _ _ => padic_series_coeff_nonneg _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → FiniteRelationWitnesses g M) + N * ρ) * a) ≤ exists_ring_maps_with_nilpotent_images 8 N :=
    ((Le.bounded_projection_nat_cast (by omega)).add (Le.mul Le.exists_exponential_counting_parameters (Le.add (fun _ => hn) ((((Le.measure_singleton_eq_zero h_le_6534).le_card_fin.le_card_fun (Le.measure_singleton_eq_zero h.exists_common_card_bound.2.2.2.2.2)).add
      ((Le.measure_singleton_eq_zero le_rfl).mul (Le.measure_singleton_eq_zero h_le_6534))).mul (Le.bounded_projection_nat_cast (by omega))))) : Le 8 N _) h.exi_138
  generalize n + (Fintype.card (Fin ρ → FiniteRelationWitnesses g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := padic_coeff_inv_two_le_one (k := k)
  change padic_series_coeff (2⁻¹ : k) + ∑ i, padic_series_coeff (κ i) + 1 ≤ _
  rw [← galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq, Nat.cast_ofNat]
  linarith
theorem pointed_extension_bound [NumberField k] (hN : ContainsSpecialLinear_1 N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (pol_105 : 0 ≤ Y) {y : β → k}
    (h : ∀ i, padic_series_coeff (y i) ≤ exists_ring_maps_with_nilpotent_images 8 N * Y) : ht y ≤ exists_ring_maps_with_nilpotent_images 9 N * Y := by
  rw [galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.measure_singleton_eq_zero c).mul (fun _ => le_rfl) : Le 9 N _) hN)) pol_105

theorem iterated_ratio_analytic_criterion : stabilizer_index_and_conjugate_bounds := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, blo_104⟩ h_mem_2487 hc fr hY
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, -⟩ := h.exists_common_card_bound
  have com_109 : 0 ≤ ht κ := (galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq κ).symm ▸ Finset.sum_nonneg fun _ _ => padic_series_coeff_nonneg _
  refine pointed_extension_bound h.exi_138 curve_point_vanishing_of_fiber_hypotheses (by linarith) fun χ => ?_
  rw [← div_one (D.gaussian_twist_jet _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := exists_ring_maps_with_nilpotent_images 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.exists_exponential_counting_parameters : Le 5 N _) h.exi_138)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, period_map_absolute_value_bound v .inl (Sum.elim D.x (D.admissible_weight_valuation_bound_1 (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun blo_104 j) i).symm⟩⟩
  have a1 := exists_maximal_valuation_coordinate_2 v H h1 0 (h1 0)
  have a2 := exists_maximal_valuation_coordinate_2 v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := exists_maximal_valuation_coordinate_2 v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : rational_coefficient_bound (exists_ring_maps_with_nilpotent_images 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (differentiable_function_integral_estimate.H.rational_coefficient_bound.pol_100 fun o _ => (differentiable_function_integral_estimate.H.rational_coefficient_bound.int ((h.e χ).2 o)).mul ((h.sq _).1.exists_polynomial_lift_with_support _)).exi_106.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl) : Le 1 N _) h.exi_138))
  have le_one_sub_inv_mul := differentiable_function_integral_estimate.H.exists_rational_coeff_bound _ k v E _ (fun p : analytic_index_space r × _ => augmented_inverse_family D.ζ D.u (fun b => D.characteristic_locus (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.exi_138.exists_ring_maps_with_nilpotent_images 1) (integer_ring_criterion_of_saturation.trans (PolynomialMatrix_4.term_le_fibre_bound 1 N)) s hE h2 fun p =>
      augmented_inverse_family_property (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (h_mem_2487 ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨evr_100, blm_100, def_100⟩ := auxiliary_height_estimate hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 le_one_sub_inv_mul
    (PolynomialMatrix_4.map_polynomial_map 3 1 N).le
  refine ⟨?_, (map_one v).le.trans def_100⟩
  rw [← hc c, pow_succ', mul_assoc, BoundedCoefficientFamily.gaussian_twist_jet, sub_eq_add_neg]
  refine hE.add evr_100 (le_trans (le_of_eq (congrArg v ?_)) blm_100)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem even_theta_relation_estimate : ExtendedRiemannHypothesis_1 := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y eventually_zero_of_wronskian_eq_zero first_factor_relation_of_product fr hY
  obtain ⟨c1, c2, -⟩ := h.exists_common_card_bound
  rw [Fintype.card_sum] at c1
  have com_109 : 0 ≤ ht κ := (galois_equivariant_correspondence_growth.has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq κ).symm ▸ Finset.sum_nonneg fun _ _ => padic_series_coeff_nonneg _
  have pol_105 : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 eventually_zero_of_wronskian_eq_zero)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, h_mem_2487⟩ : ∃ Ω : is_admissible_complex_matrix g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.characteristic_locus (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ConjugatePeriodLattice M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.admissible_weight_valuation_bound_1 (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨valuation_det_le_of_span, m, inj, hcb⟩ : ∃ valuation_det_le_of_span : (Fin (ρ + 1) → k) → D.field_absolute_value → k, (∀ x, valuation_det_le_of_span x ∈ W) ∧ (∀ x, valuation_det_le_of_span x = 0 → x = 0) ∧
      ∀ x j, valuation_det_le_of_span x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have def_101 : ∀ x p, D.characteristic_locus (valuation_det_le_of_span x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [BoundedCoefficientFamily.characteristic_locus, hcb, dotProduct, h_mem_2487, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have ist_100 : ∀ x c χ, D.admissible_weight_valuation_bound_1 (valuation_det_le_of_span x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [BoundedCoefficientFamily.admissible_weight_valuation_bound_1, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have matrix_criterion_of_valuation_reduction : ∀ δ ∈ W, D.characteristic_locus δ = 0 → ∀ c χ, D.admissible_weight_valuation_bound_1 δ (c, χ) = D.admissible_weight_valuation_bound_1 δ (D.c₀, χ) := fun δ a z c χ =>
    (h.weight_bound_eq_characteristic_sum c χ).elim fun J e => sub_eq_zero.1 ((e δ (first_factor_relation_of_product δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.characteristic_locus (valuation_det_le_of_span x) = 0 := funext fun p => (def_101 x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.derivation_coordinate_eq_sum c o a).elim fun J e => (e _ (first_factor_relation_of_product _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((matrix_criterion_of_valuation_reduction _ (m x) z c χ).trans ((ist_100 x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.period_pair_kernel_criterion c χ))
  have key : ∀ I : Fin (ρ + 1) → is_admissible_complex_matrix g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI eva_108 c => by
    refine determinant_row_replacement ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) eva_108
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.weight_bound_eq_characteristic_sum c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, h_mem_2487, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (first_factor_relation_of_product _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : padic_series_coeff (0 : k) ≤ exists_ring_maps_with_nilpotent_images 8 N * Y := le_trans (by simp [padic_series_coeff]) (mul_nonneg (Nat.cast_nonneg _) pol_105)
  obtain ⟨x, x0, x1, deformed_anticommutator⟩ | ⟨Z, J, mixed_anticommutator_eq_scaled_delta, y2⟩ := PolynomialIndependence_7.exists_bounded_specializations k {z | padic_series_coeff z ≤ exists_ring_maps_with_nilpotent_images 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases power_growth_estimate_of_le_pow : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [power_growth_estimate_of_le_pow, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, first_factor_relation_of_product _ (B i).2⟩) power_growth_estimate_of_le_pow fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → is_admissible_complex_matrix g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, h_mem_2487 p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) power_growth_estimate_of_le_pow c]
      exact ⟨fin I, fin I'⟩
  · have z : D.characteristic_locus (valuation_det_le_of_span x) = 0 := funext fun p => (def_101 x p).trans (x1 p)
    exact .inl ⟨valuation_det_le_of_span x, m x, fun e => x0 (inj x e), z, h.gaussian_jet_zero_of_characteristic z, pointed_extension_bound h.exi_138 ((Nat.le_add_left _ _).trans c1) pol_105
      fun ⟨c, χ⟩ => by rw [matrix_criterion_of_valuation_reduction _ (m x) z, ist_100]; exact deformed_anticommutator χ⟩
  · exact .inr ⟨ρ, fun i => valuation_det_le_of_span fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (def_101 _ _).trans (congrFun (congrFun mixed_anticommutator_eq_scaled_delta j) i)⟩, pointed_extension_bound h.exi_138 c2 pol_105 fun p => by rw [def_101]; exact y2 p 0⟩
end differentiable_function_integral_estimate.rational_matrix_bound
