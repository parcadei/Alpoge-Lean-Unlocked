module
public import P.ExistsRingMapsWithNilpotentImages_M94187

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace PolynomialLogSize
variable {α β σ φ ι : Type} {κ : ℕ}

theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

theorem integer_height_mul_le (x y : ℤ) : derivation_finset_prod (x * y) ≤ derivation_finset_prod x + derivation_finset_prod y := by
  unfold derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def witt_weight_bound (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace witt_weight_bound
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : witt_weight_bound B F) (hB : B ≤ B') : witt_weight_bound B' F := fun a => (h a).trans hB

theorem add (h : witt_weight_bound B F) (h' : witt_weight_bound B' G) : witt_weight_bound (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem fg_adjoin_and_is_transcendence_basis (h : witt_weight_bound B F) (h' : witt_weight_bound B' G) : witt_weight_bound (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem witt_weight_bound_monomial (b : ι →₀ ℕ) : witt_weight_bound 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem witt_weight_bound_mul_var (h : witt_weight_bound B F) (l : ι) : witt_weight_bound B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : witt_weight_bound B F) : witt_weight_bound B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem witt_weight_bound_of_negligible_height {k Q : ℕ} {J : ℝ} (h : has_negligible_height k (2 * Q + 1) J F) : witt_weight_bound (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : derivation_finset_prod (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem negligible_height_of_weight_bound {k Q : ℕ} {J : ℝ} (blo_104 : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : witt_weight_bound (3 * Real.exp (J / (2 * Q + 1))) F) :
    has_negligible_height k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : derivation_finset_prod (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end witt_weight_bound

theorem partial_deriv_bound_injective_1 : Function.Injective (padic_complex_valuation_partial_deriv (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem negligible_height_rational_substitution {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E weighted_coefficient_identity_1 Q : ℕ} {J : ℝ} (blo_104 : 4 * Q ≤ J)
    (hden : has_negligible_height k (2 * Q + 1) J den) (hnum : ∀ l, has_negligible_height k (2 * Q + 1) J (num l)) (det_ne_zero_1 : k + E + κ + 2 ≤ weighted_coefficient_identity_1) (i : CanonicalAnticommutationRelations β σ κ) :
    has_negligible_height weighted_coefficient_identity_1 Q J (cubic_splitting_height_estimate κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) blo_104) (by positivity))
  have total_degree_X_and_coeff_le_one : ∀ l : FilteredNilpotentSystem α β σ κ, witt_weight_bound 1 (X l) := fun l => witt_weight_bound.witt_weight_bound_monomial _
  have dX : ∀ l : FilteredNilpotentSystem α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have continuous_dbar_norm_sq_sum := (witt_weight_bound.witt_weight_bound_of_negligible_height hden).rename (partial_deriv_bound_injective_1 (β := β) (σ := σ) (κ := κ))
  have cartan_type_d_apply := (totalDegree_rename_le (padic_complex_valuation_partial_deriv β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine witt_weight_bound.negligible_height_of_weight_bound blo_104 ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((continuous_dbar_norm_sq_sum.witt_weight_bound_mul_var _).fg_adjoin_and_is_transcendence_basis ((witt_weight_bound.witt_weight_bound_of_negligible_height (hnum w)).rename partial_deriv_bound_injective_1)).mono (by linarith))
    · exact (Nat.add_le_add cartan_type_d_apply (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [cubic_splitting_height_estimate]
    split_ifs
    · exact witt_weight_bound.negligible_height_of_weight_bound blo_104 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (cartan_type_d_apply.trans (by omega))))
        (((total_degree_X_and_coeff_le_one _).fg_adjoin_and_is_transcendence_basis continuous_dbar_norm_sq_sum).mono (by linarith))
    · refine witt_weight_bound.negligible_height_of_weight_bound blo_104 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((total_degree_X_and_coeff_le_one _).fg_adjoin_and_is_transcendence_basis ((witt_weight_bound.witt_weight_bound_monomial 0).add ((witt_weight_bound.witt_weight_bound_monomial _).witt_weight_bound_mul_var _))).mono (by linarith)
  · refine witt_weight_bound.negligible_height_of_weight_bound blo_104 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [cubic_splitting_height_estimate, mul_comm (X (hom_200 b)), rename_monomial]
      exact ((total_degree_X_and_coeff_le_one _).fg_adjoin_and_is_transcendence_basis (((witt_weight_bound.witt_weight_bound_monomial _).witt_weight_bound_mul_var _).add ((total_degree_X_and_coeff_le_one _).witt_weight_bound_mul_var _))).mono (by linarith)

def derivation_bound_of_polynomial_system (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : polynomial_variable_index_1 σ κ → ℤ) (w y : polynomial_variable_index_1 σ κ → polynomial_variable_index_1 σ κ → ℤ) : FilteredNilpotentSystem α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def homogeneous_elimination_estimate (τ : α ⊕ β → ℝ) (c c' : ℝ) : FilteredNilpotentSystem α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem weighted_coefficient_lower_bounds {k κ E k' m C a weighted_coefficient_identity_1 : ℕ} (hk : 0 < k) (h : substitution_degree_bound k κ E k' m C a ≤ weighted_coefficient_identity_1) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ weighted_coefficient_identity_1 ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ weighted_coefficient_identity_1 ∧
      4 * m ≤ weighted_coefficient_identity_1 ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ weighted_coefficient_identity_1 ∧ a ≤ weighted_coefficient_identity_1 ∧ k + E + κ + 2 ≤ weighted_coefficient_identity_1 := by
  rw [substitution_degree_bound] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem eval_substitution_of_denominator_relations {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : polynomial_variable_index_1 σ κ → ℤ} {w y : polynomial_variable_index_1 σ κ → polynomial_variable_index_1 σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : CanonicalAnticommutationRelations β σ κ) :
    eval (derivation_bound_of_polynomial_system z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (cubic_splitting_height_estimate κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [cubic_splitting_height_estimate, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [cubic_splitting_height_estimate]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [cubic_splitting_height_estimate, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem coordinate_height_bound_of_input_bounds {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : polynomial_variable_index_1 σ κ → ℤ} {w y : polynomial_variable_index_1 σ κ → polynomial_variable_index_1 σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, derivation_finset_prod (c j) ≤ x * J) (ht : ∀ b, derivation_finset_prod (t b) ≤ x * J)
    (hw : ∀ b i, derivation_finset_prod (w b i) ≤ x * J) (hy : ∀ b i, derivation_finset_prod (y b i) ≤ x' * J) (hx : x' ≤ x) (l : FilteredNilpotentSystem α β σ κ) :
    derivation_finset_prod (derivation_bound_of_polynomial_system z c t w y l) ≤ homogeneous_elimination_estimate τ x x' l * J ∧ homogeneous_elimination_estimate τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem root_coordinate_height_estimate [Fintype φ] (z : ι → ℤ) (lv : ι) (root_system_element : φ → ι) {weighted_coefficient_identity_1 Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (blo_104 : 4 * Q ≤ J)
    (h1 : 1 ≤ weighted_coefficient_identity_1) (ha : a ≤ weighted_coefficient_identity_1) (wed_100 : 0 < z lv ∧ derivation_finset_prod (z lv) ≤ weighted_coefficient_identity_1 * J) (hu : ∀ f, 0 < z (root_system_element f) ∧ derivation_finset_prod (z (root_system_element f)) ≤ weighted_coefficient_identity_1 * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (root_system_element f)) (z (root_system_element f'))) (hγ : ∀ j, 0 ≤ γ j)
    (symmetric_shear_conjugation : γ 0 + 1 / weighted_coefficient_identity_1 ≤ derivation_finset_prod (z lv) / J) (g1 : γ 1 + 1 / weighted_coefficient_identity_1 ≤ a * ∑ f, derivation_finset_prod (z (root_system_element f)) / J) (g2 : γ 2 + 1 / weighted_coefficient_identity_1 ≤ derivation_finset_prod (z lv) / J) :
    ∀ j < 3, (∀ f, has_negligible_height weighted_coefficient_identity_1 Q J (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f) ∧ exists_finsupp_finite_place_exponents 1 (fun _ => a) j f ≤ weighted_coefficient_identity_1 ∧
        0 < eval z (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f) ∧ derivation_finset_prod (eval z (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f)) ≤ weighted_coefficient_identity_1 * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f))
        (eval z (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / weighted_coefficient_identity_1 ≤ ∑ f, (exists_finsupp_finite_place_exponents 1 (fun _ => a) j f : ℕ) * (derivation_finset_prod (eval z (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f)) / J) := by
  have complex_block_matrix : 0 ≤ J := le_trans (by positivity) blo_104
  have h_loc_17031 : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → has_negligible_height weighted_coefficient_identity_1 Q J (monomial b 1) := fun b hb =>
    witt_weight_bound.negligible_height_of_weight_bound blo_104 (hb.trans h1) ((witt_weight_bound.witt_weight_bound_monomial b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have h_loc_6985 : has_negligible_height weighted_coefficient_identity_1 Q J (1 : MvPolynomial ι ℤ) := h_loc_17031 0 (by simp)
  have h_loc_4855 : ∀ l, has_negligible_height weighted_coefficient_identity_1 Q J (X l : MvPolynomial ι ℤ) := fun l => h_loc_17031 _ (totalDegree_X l).le
  have h_loc_13474 : derivation_finset_prod 1 = 0 := by simp [derivation_finset_prod]
  have h_loc_23660 : (0 : ℝ) ≤ weighted_coefficient_identity_1 * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [exists_finsupp_finite_place_exponents, h_loc_6985, h_loc_4855, h1, wed_100, h_loc_13474, h_loc_23660]
  · rintro (_ | f) (_ | f') h <;> simp_all [exists_finsupp_finite_place_exponents, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, exists_finsupp_finite_place_exponents, h_loc_13474] using symmetric_shear_conjugation
  · rintro (_ | f) <;> simp [exists_finsupp_finite_place_exponents, h_loc_6985, h_loc_4855, h1, ha, hu, h_loc_13474, h_loc_23660]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [exists_finsupp_finite_place_exponents, isCoprime_one_left]
    · simp [exists_finsupp_finite_place_exponents, isCoprime_one_right]
    · simp only [exists_finsupp_finite_place_exponents, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, exists_finsupp_finite_place_exponents, h_loc_13474, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [exists_finsupp_finite_place_exponents, h_loc_6985, h_loc_4855, h1, wed_100, h_loc_13474, h_loc_23660]
  · rintro (_ | f) (_ | f') h <;> simp_all [exists_finsupp_finite_place_exponents, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, exists_finsupp_finite_place_exponents, h_loc_13474] using g2

open PrimePolynomialFamily

theorem padic_root_coordinate_transform {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (root_system_element : φ → ι) (a : ℕ) :
    (fun j f => disjoint_average_norm_dist_bounds p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _)
      (exists_finsupp_finite_place_exponents (X lv) (fun f => X (root_system_element f)) j f)) ^ exists_finsupp_finite_place_exponents 1 (fun _ => a) j f) =
      exists_finsupp_finite_place_exponents (padic_polynomial_hom p n _ (X lv)) fun f => padic_polynomial_hom p n _ (X (root_system_element f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [exists_finsupp_finite_place_exponents, padic_matrix_polynomial_transform]

theorem padic_sum_coordinate_data_1 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0) : sum_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := padic_coordinate_sum_identity hn (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) den
  have h₂ := map_aeval_int (Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (witt_component_hom_1 p n (PrimeLocalAnalysis.padic_matrix_set_transform p)), h₁]
  exact congrArg _ h₂

theorem linear_system_of_det_ne_zero [Fintype (polynomial_variable_index_1 σ κ)] [DecidableEq (polynomial_variable_index_1 σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : polynomial_variable_index_1 σ κ → polynomial_variable_index_1 σ κ → ℤ} (dif_105 : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : polynomial_variable_index_1 σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : polynomial_variable_index_1 σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact dif_105
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (homogeneous_eq_sum_coeff_smul_monomial hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end PolynomialLogSize
open PolynomialLogSize PrimePolynomialFamily

theorem finite_index_criterion_9 : period_family_condition := by
  intro hT h3 hB contains_special_linear_2 uniform_number_field_tuple_estimate α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ weighted_coefficient_identity_1 h_arg_3000 integral_transform_congruence _ _ hn hk hm hAlg h_loc_18763 h_loc_4318 det_ne_zero_1
    J z den num e u τ γ M blo_104 he hz hden hnum has_matrix_derivative_at_ratio hrel hu hcop hγ hsum hM h_loc_9014 hP
  by_contra hno
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := weighted_coefficient_lower_bounds hk det_ne_zero_1
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg curve_point_bound_of_auxiliary_bounds
  push_cast at blo_104
  have p1 : (0 : ℝ) ≤ h_arg_3000 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have projection_eq_of_bracket_eq_zero : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have transpose_mul_form_eq_form_mul : (0 : ℝ) ≤ integral_transform_congruence := Nat.cast_nonneg _
  have complex_sequence_estimate : 1 ≤ J := by linarith only [blo_104, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul]
  have h_le_6736 : 4 * integral_transform_congruence ≤ J := by linarith only [blo_104, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul]
  have complex_block_matrix : 0 < J := one_pos.trans_le complex_sequence_estimate
  have com_109 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_loc_6141 : (k : ℝ) ≤ weighted_coefficient_identity_1 := Nat.cast_le.2 (by omega)
  have rational_box_approximation_of_definable_1 : ∀ l, derivation_finset_prod (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 complex_block_matrix.le)
  have lift_residue_coordinates_2 : derivation_finset_prod (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := uniform_number_field_tuple_estimate α den (z ∘ .inl) k J (k * J) hden.1 complex_block_matrix.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (arithmetic_product_nonneg _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => rational_box_approximation_of_definable_1 _
    linarith only [this, blo_104, p1, p2, transpose_mul_form_eq_form_mul]
  obtain ⟨a', v0, h_arg_9271, h_arg_160, h_arg_13587⟩ := contains_special_linear_2 _ E ((k * k' + κ * k + 2) * J) has_matrix_derivative_at_ratio (by positivity)
  have bracket_quadratic_form_le : (0 : ℝ) ≤ k * k' * J := by positivity
  have definable_formula_exists_arrays : (0 : ℝ) ≤ κ * k * J := by positivity
  have eva_104 : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, dif_105, h_le_4400, log_height_le_of_size_bound⟩ := h_loc_18763 J (fun s => z (.inl (e s))) _ (by linarith only [blo_104, p1, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul])
    (fun s => rational_box_approximation_of_definable_1 _) v0 (by linarith only [h_arg_9271, bracket_quadratic_form_le]) hno
  have h_loc_4896 := eval_substitution_of_denominator_relations hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 h_arg_9271 h_arg_160 h_le_4400 log_height_le_of_size_bound h_loc_4896
  have vS : derivation_finset_prod v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [h_arg_160, complex_sequence_estimate, mul_le_mul_of_nonneg_left lift_residue_coordinates_2 (Nat.cast_nonneg (α := ℝ) E)]
  have scalar_extension_condition_1 : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ weighted_coefficient_identity_1 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) complex_block_matrix.le
  have lifting_relation_term : derivation_finset_prod v ≤ weighted_coefficient_identity_1 * J := vS.trans scalar_extension_condition_1
  have bounded_relation_complexity_of_projection : (k ^ 2 + 2 : ℝ) * J ≤ weighted_coefficient_identity_1 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ weighted_coefficient_identity_1)) complex_block_matrix.le
  have number_field_polynomial_data_2 : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have lift_eq_neg_adjoint_transpose : k * k' + 2 ≤ derivation_finset_prod v / J := (le_div_iff₀ complex_block_matrix).2 (by linarith only [h_arg_9271, definable_formula_exists_arrays])
  have h_le_4986 : derivation_finset_prod v / J ≤ weighted_coefficient_identity_1 := (div_le_iff₀ complex_block_matrix).2 lifting_relation_term
  have h_loc_11404 : (0 : ℝ) ≤ k * k' := by positivity
  have h_loc_24819 : 1 / (weighted_coefficient_identity_1 : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast curve_point_vanishing_of_fiber_hypotheses)
  have complex_linear_part_basis : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, h_loc_22239⟩ : ∃ x, x = derivation_finset_prod v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [h_loc_22239, lift_eq_neg_adjoint_transpose, h_loc_11404, number_field_polynomial_data_2]
  have h_loc_22455 : derivation_finset_prod v - J / (4 * m) = γ₂ * J := by
    rw [h_loc_22239]
    field_simp
  obtain ⟨G, period_function_space, extend_with_witnesses, G2, PlaneCurveParametrizationData⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, h_loc_18412, hkp, hF⟩ := h_loc_4318 J (derivation_bound_of_polynomial_system z ![eval (z ∘ .inl) den, a', v] t' w y) (cubic_splitting_height_estimate κ den num e E)
    (exists_finsupp_finite_place_exponents (X (first_factor_relation_of_product 2)) fun f => X (padic_complex_valuation_partial_deriv β σ κ (u f))) (exists_finsupp_finite_place_exponents 1 fun _ => a) (homogeneous_elimination_estimate τ weighted_coefficient_identity_1 γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [blo_104, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul])
    (coordinate_height_bound_of_input_bounds (fun l => ⟨(hz l).1, (hz l).2.2.trans h_loc_6141⟩)
      (Fin.forall_fin_succ.2 ⟨lift_residue_coordinates_2.trans bounded_relation_complexity_of_projection, Fin.forall_fin_two.2 ⟨h_arg_13587.trans (by linarith only [scalar_extension_condition_1, eva_104, complex_sequence_estimate]), lifting_relation_term⟩⟩)
      (fun b => (log_height_le_of_size_bound b b).2.1.trans lifting_relation_term) (fun b i => (log_height_le_of_size_bound b i).2.2.trans lifting_relation_term) (fun b i => (log_height_le_of_size_bound b i).1.trans_eq h_loc_22455)
      (by linarith only [h_loc_22239, h_le_4986, m0]))
    (fun i => ⟨negligible_height_rational_substitution e h_le_6736 hden hnum valuation_extension_of_approximation i, h_loc_4896 i⟩)
    (root_coordinate_height_estimate _ _ _ h_le_6736 (by omega) curve_point_bound_of_auxiliary_bounds ⟨v0, lifting_relation_term⟩ (fun f => ⟨hu f, (rational_box_approximation_of_definable_1 _).trans (mul_le_mul_of_nonneg_right h_loc_6141 complex_block_matrix.le)⟩) hcop PlaneCurveParametrizationData
      (show _ ≤ derivation_finset_prod v / J by linarith only [period_function_space, lift_eq_neg_adjoint_transpose, h_loc_24819, number_field_polynomial_data_2])
      (show _ ≤ a * ∑ f, derivation_finset_prod (z (.inl (u f))) / J by
        linarith only [extend_with_witnesses, complex_linear_part_basis, h_loc_24819, number_field_polynomial_data_2, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ derivation_finset_prod v / J by linarith only [G2, h_loc_22239, h_loc_24819]))
    (mul_ne_zero (mul_ne_zero hM has_matrix_derivative_at_ratio) dif_105)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ weighted_coefficient_identity_1 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) complex_block_matrix.le
      linarith only [this, h_loc_9014, lift_residue_coordinates_2, h_le_4400, integer_height_mul_le (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        integer_height_mul_le M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have h_loc_21882 : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := fun x hx h =>
    h_loc_18412 (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, h_loc_6642, combine_arithmetic_bounds⟩ := hP p (by omega) fun h => h_loc_18412 ((h.mul_right _).mul_right _)
  have h_loc_15721 : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (h_loc_15721 hden.1) (fun l => h_loc_15721 (hnum l).1)
    (padic_sum_coordinate_data_1 hn (h_loc_21882 _ ((dvd_mul_left _ _).mul_right _))) combine_arithmetic_bounds
  obtain ⟨h, h0, hh, h_loc_13536⟩ := growth_duality_polynomial_estimate hT h3 hB hn hk hden.1 out (τ := homogeneous_elimination_estimate τ weighted_coefficient_identity_1 γ₂) (γ := G)
    (fun l => (hz l).2) hγ h_loc_6642 period_function_space extend_with_witnesses (PlaneCurveParametrizationData 2) (fun _ _ => G2.ge) integer_ring_criterion_of_saturation
  rw [padic_root_coordinate_transform] at hF
  refine h0 (linear_system_of_det_ne_zero hh (h_loc_21882 _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (h_loc_13536 b)
  simp only [map_sum, map_smul, padic_variable_transform, eval_witt_coordinate hn, integer_witt_lift, map_intCast, smul_eq_mul] at this
  exact this

theorem multivariate_growth_condition : polynomial_substitution_condition_3 := by
  intro h3 hB contains_special_linear_2 uniform_number_field_tuple_estimate h_loc_18763 h_loc_4318 hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := h_loc_18763 hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨weighted_coefficient_identity_1, det_ne_zero_1⟩ : ∃ weighted_coefficient_identity_1, weighted_coefficient_identity_1 = substitution_degree_bound k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (FilteredNilpotentSystem α β σ κ) +
    Fintype.card (CanonicalAnticommutationRelations β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : weighted_coefficient_identity_1 ≤ 4 * weighted_coefficient_identity_1 ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := h_loc_4318 (FilteredNilpotentSystem α β σ κ) (CanonicalAnticommutationRelations β σ κ) (Option φ) n 3 (4 * weighted_coefficient_identity_1 ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 => ?_⟩
  obtain ⟨H, H0, bounded_field_representation, finite_place_sum, lattice_hermite_polynomial⟩ := finite_index_criterion_9 hT h3 hB contains_special_linear_2 uniform_number_field_tuple_estimate α β σ φ n k t κ E k' (m + 1) J₁ C₁ weighted_coefficient_identity_1 J₀ Q hn hk m.succ_pos hA hS
    (differential_polynomial_bound_1 (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190
  exact ⟨H, H0, bounded_field_representation, ⟨finite_place_sum.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (arithmetic_product_nonneg _)).trans (finite_place_sum.2 b)⟩, lattice_hermite_polynomial⟩

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
