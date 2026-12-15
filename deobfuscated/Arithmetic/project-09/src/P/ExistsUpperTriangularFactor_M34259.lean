import P.ExistsNonzeroIntegerSpecialization_M38878
import P.IntegerHeightMulLe_M63757
import P.TensorMapOfPureTensorFormula_M05968

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1 ConstantTuple_1.submodule_growth_condition

namespace PolynomialRelations_3
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem deriv_mul_eventually {L : Type} (v : RelationTerm fun _ : L => m + 1) : exists_monic_division_degree_bound p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [exists_monic_division_degree_bound]
  field_simp
  ring

theorem augmented_weight_mul_pow_eq_index (a : Mat_100 fun _ : augmented_variable_index ι φ s => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (augmented_weights (m + 1) k τ) a * (p : ℝ) ^ m = weighted_monomial_index p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels, weighted_monomial_index]
  | add a b ha hb => rw [support_partial_degree_add, add_mul, ha, hb, weighted_monomial_index, weighted_monomial_index, weighted_monomial_index, map_add, Nat.cast_add]
  | single v c =>
    have e : augmented_weights (m + 1) k τ v.1.1 = augmented_exponent (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [augmented_weights, augmented_exponent]
    rw [MultivariatePolynomials_1.weight_single_1, weighted_monomial_index, Finsupp.weight_single, mul_assoc, mul_assoc, deriv_mul_eventually, e, smul_eq_mul]
    push_cast
    rfl

theorem mem_weighted_submodule_iff_filtration {N : ℕ} {F : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1} :
    F ∈ augmented_weight_submodule p K (m + 1) k τ N ↔ F ∈ weight_filtration_1 p _ K (augmented_weights (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show weighted_monomial_index p (m + 1) k τ a ≤ N ↔ finrank_adjoin_le_card_of_galois_labels p _ a ≤ _
  rw [le_div_iff₀ hp, augmented_weight_mul_pow_eq_index, Nat.cast_le]

theorem specialization_mem_augmented_weight {N : ℕ} {T : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1} (h : T ∈ weighted_polynomial_submodule p K (m + 1) k τ N) :
    exists_nonzero_integer_specialization K (m + 1) m.succ_pos T ∈ augmented_weight_submodule p K (m + 1) k τ N := by
  classical
  have key := (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => m + 1) =>
      ((augmented_exponent (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).eval_mem_complexity_filtration (MultivariatePolynomial_2.constant_mem_weight_zero_2 _)
    (fun v => ((augmented_exponent (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => exists_nonzero_integer_specialization K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [exists_nonzero_integer_specialization, aeval_X]
      split_ifs
      · exact MultivariatePolynomial_2.monotone_weight_filtration _ (Int.natCast_nonneg _) (MultivariatePolynomial_2.Mri_100.one _)
      · exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ v)
    fun a ha => by rw [MultivariatePolynomial_2.weight_int_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => exists_nonzero_integer_specialization K (m + 1) m.succ_pos (X v)) T = exists_nonzero_integer_specialization K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (e ▸ key) a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def theta_relations_of_base (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem right_variable_mem_weighted_submodule {x : ℝ} {B : Pol_101 K fun _ : κ => m + 1} (h : B ∈ weighted_polynomial_submodule_1 p _ K 1 1 ⊓ weight_filtration_1 p _ K 1 x) :
    ev K _ (fun i => exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (theta_relations_of_base κ)) 1 ⊓ weight_filtration_1 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨submodule_growth_condition.tensor_map_of_pure_tensor_formula _ fun a ha => ?_, MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (fun _ : κ ⊕ κ => m + 1) K (m + 1) (theta_relations_of_base κ) (0 : WittCoordinateLift p _ K))
        (if y ∈ theta_relations_of_base κ then -1 else 0) m (exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := witt_coordinate_difference (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (theta_relations_of_base κ) (0 : WittCoordinateLift p _ K) y
        (Nat.lt_succ_self m)
      simpa [WittCoordinateLift.map] using this
    have h1 := MultivariatePolynomials_1.valuation_bound_monomial_eval (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).ideal_morphism_transport (by simp [theta_relations_of_base])) a
    rw [period_action_zero, AlgHom.id_apply] at h1
    exact mem_filtration_iff_support.2 fun b hb => (mem_filtration_iff_support.1 h.1 a ha).trans (mem_filtration_iff_support.1 h1 b hb)
  · exact ((witt_coeff_universal_support (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (witt_coeff_universal_support (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).ideal_morphism_transport (by simp)

theorem exists_upper_triangular_factor {b : WittCoordinateLift p κ (Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1)}
    {r : WittCoordinateLift p (base_or_paired_fiber_index κ φ s) (Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ augmented_weight_submodule p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : Mat_100 (fun _ : augmented_variable_index ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = aeval_sum_eq_zero_iff ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ weighted_polynomial_submodule p K (m + 1) k τ (e i * p ^ j))
    (a : Mat_100 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1) (a' : Mat_100 fun _ : base_or_paired_fiber_index κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (exists_nonzero_integer_specialization K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        exists_nonzero_integer_specialization K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ weighted_polynomial_submodule p K (m + 1) k τ N ∧ finrank_adjoin_le_card_of_galois_labels p 1 a' = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (theta_relations_of_base κ)) a ∧
      (N : ℝ) ≤ c * finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ∧
      β ∈ weight_filtration_1 p _ K (augmented_weights (m + 1) k τ) (m * finrank_adjoin_le_card_of_galois_labels p 1 a) ∧ β ∈ weight_filtration_1 p _ K 1 (m * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : augmented_variable_index ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : Pol_101 K fun _ : augmented_variable_index ι φ s => m + 1) ∈ weight_filtration_1 p _ K ω x :=
    fun ω x hx => wef_100 hx (by simpa using pow_mem_weight_filtration_4 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : base_or_paired_fiber_index κ φ s => m + 1) r (monomial 0 1) ∈ weighted_polynomial_submodule p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : Mat_100 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [finrank_adjoin_le_card_of_galois_labels], by simp [finrank_adjoin_le_card_of_galois_labels], one _ (by simp [finrank_adjoin_le_card_of_galois_labels]), one _ (by simp [finrank_adjoin_le_card_of_galois_labels])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := hx
    obtain ⟨N', β', a'', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_of_mem_mul_support hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 wed_100))
    · rw [support_partial_degree_add, support_partial_degree_add, spe_100, map_ring_bifiltration_exp_mul_exp]
    · rw [support_partial_degree_add, Nat.cast_add]
      linarith
    · rw [support_partial_degree_add, mul_add]
      exact mul_mem_weight_filtration_add_2 integral_polynomial_hypothesis_of_aux_conditions bracket_eq_zero_of_fixed
    · rw [support_partial_degree_add, mul_add]
      exact mul_mem_weight_filtration_add_2 eval_zero_combination_eq_sq bracket_map_of_fixed_vector
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := deriv_mul_eventually (p := p) v
    have h0 := (monic_division_degree_bound_pos (p := p) v).le
    simp only [MultivariatePolynomials_1.weight_single_1 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : Pol_101 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_variable]
    generalize wed_100 : exists_monic_division_degree_bound p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_weighted_submodule_iff_filtration.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [finrank_adjoin_le_card_of_galois_labels, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, theta_relations_of_base],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_iff_support_weight_le.2 fun z hz => le_trans (le_of_eq ?_) (mem_iff_support_weight_le.1 h1 z hz)⟩
      simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : RelationTerm fun _ : base_or_paired_fiber_index κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have weighted_idempotent_presentation : ev K (fun _ : base_or_paired_fiber_index κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : Pol_101 K fun _ : base_or_paired_fiber_index κ φ s => m + 1) = X w from rfl, ev_variable, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [weighted_idempotent_presentation, mul_one]; rfl, weighted_idempotent_presentation ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [MultivariatePolynomials_1.weight_single_1, ← wed_100]
        simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, theta_relations_of_base, exists_monic_division_degree_bound, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end PolynomialRelations_3
open PolynomialRelations_3

theorem polynomial_condition_of_finite_family (hH : polynomial_relation_existence_condition) (hΦ : mv_polynomial_presentation_condition) (hB : integer_specialization_conversion_condition) (hP : augmented_witt_lift_coeff_eval) (hR : augmented_witt_lift_coeff_mem_weighted_submodule) : augmented_witt_filtered_product_membership := by
  classical
  intro ι κ φ _ _ _ n s k hn integer_ring_criterion_of_saturation τ ρ u p _ hτ hρ
  rintro _ ⟨B, weight_le, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p)
  have h_loc_18230 := fun l => polynomial_product_bound.lift_le_mul_sq (m + 1) k τ l (hτ l).2
  obtain ⟨dA, h_loc_7880⟩ := (hΦ ι φ (m + 1) s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_iff_support_weight_le.2 fun a ha => (adjoint_bound_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_loc_18230 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (Nat.cast_nonneg _))
        simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_upper_triangular_factor (r := augmented_witt_lift (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (polynomial_product_bound.weighted_degree_le_total_degree_mul _ (ρ i) _ h_loc_18230).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (PrimeLocalAnalysis.padic_matrix_set_transform p) (weighted_degree (exists_integral_lift_of_integer (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have log_terms_le_fractional_powers : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ triple_packing_mul_cube (m + 1) k := by
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := exists_uniform_valuation_bound_of_is_algebraic 4 (by norm_num)
    have h3 := exists_uniform_valuation_bound_of_is_algebraic 3 (by norm_num)
    have h4 := exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num)
    rw [triple_packing_mul_cube, packing_parameter_bound_1]
    nlinarith
  have exi_138 : 2 * k ≤ trace_projected_ad_mul_ad k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [trace_projected_ad_mul_ad]
    omega
  generalize augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k τ = Φ at dA h_loc_7880 phi ⊢
  generalize hz : (Sum.elim (fun i => augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1)
    (weighted_degree (exists_integral_lift_of_integer (m + 1) k τ) (ρ i))) fun i => WittVector.map (exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) m.succ_pos).toRingHom
      (augmented_witt_lift (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (padic_polynomial_atlas_3 p (m + 1) ρ) B) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl i) *
        exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr i)) B) := by
    rw [map_coordinate_eval, map_coordinate_eval]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) B
    have t := fun y => truncate_eval_universal_witt (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1)) (hom (s := s) (exists_integral_lift_of_integer (m + 1) k τ) (weighted_degree (exists_integral_lift_of_integer (m + 1) k τ) (ρ i)) (ρ i))) :=
      MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [WittCoordinateLift.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_filtration_1 p _ _ (augmented_weights (m + 1) k τ) (triple_packing_mul_cube (m + 1) k) ∧ weighted_polynomial_atlas_transform p _ (m + 1) k hn τ (triple_packing_mul_cube (m + 1) k) (X * Φ A) ∈
        associated_submodule_2 p _ (m + 1) (trace_projected_ad_mul_ad k) (augmented_witt_lift (s := s) p (m + 1) k τ ρ u) * weight_filtration_1 p _ _ 1 (2 * (triple_packing_mul_cube (m + 1) k : ℝ)) :=
    ⟨(weight_filtration_1 p _ _ (augmented_weights (m + 1) k τ) (triple_packing_mul_cube (m + 1) k) ⊓ (associated_submodule_2 p _ (m + 1) (trace_projected_ad_mul_ad k) (augmented_witt_lift (s := s) p (m + 1) k τ ρ u) *
      weight_filtration_1 p _ _ 1 (2 * (triple_packing_mul_cube (m + 1) k : ℝ))).comap ({
        toFun := weighted_polynomial_atlas_transform p _ (m + 1) k hn τ (triple_packing_mul_cube (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← int_109, e]
  refine submodule_growth_condition.tensor_map_of_pure_tensor_formula _ fun a ha => ?_
  have lo := mem_filtration_iff_support.1 (right_variable_mem_weighted_submodule weight_le).1 a ha
  have hi := mem_iff_support_weight_le.1 (right_variable_mem_weighted_submodule weight_le).2 a ha
  obtain ⟨N, β, a', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 finite_prime_condition_of_max_valuation_diff).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have power_growth_estimate_of_le_pow := mul_le_mul_of_nonneg_left hi m0
  have galois_measure_condition_3 := (Nat.cast_le (α := ℝ)).2 log_terms_le_fractional_powers
  have bracket_quadratic_form_le : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have definable_formula_exists_arrays : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 power_growth_estimate_of_le_pow galois_measure_condition_3 dA h_loc_7880 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * triple_packing_mul_cube (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ triple_packing_mul_cube (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have polynomial_bound_by_sixth_power : (N' : ℝ) / (p : ℝ) ^ m = triple_packing_mul_cube (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have tez_100 := specialization_mem_augmented_weight e2
  have twm_100 : β * Φ A ∈ weight_filtration_1 p _ _ (augmented_weights (m + 1) k τ) (N' / (p : ℝ) ^ m) := wef_100 (by linarith) (mul_mem_weight_filtration_add_2 integral_polynomial_hypothesis_of_aux_conditions dA)
  rw [int_109, e1, mul_assoc]
  refine ⟨wef_100 (by linarith) (mul_mem_weight_filtration_add_2 (mem_weighted_submodule_iff_filtration.1 tez_100) twm_100), ?_⟩
  rw [weighted_polynomial_atlas_transform, Nat.add_sub_cancel, hN', (law N N' _ _).1 tez_100 (mem_weighted_submodule_iff_filtration.2 twm_100), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_filtration_iff_support.2 fun x hx => ?_, mem_iff_support_weight_le.2 fun x hx => ?_⟩, rfl⟩
    (wef_100 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_weight_filtration_add_2 eval_zero_combination_eq_sq h_loc_7880)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), spe_100]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), spe_100]
    refine ((adjoint_bound_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast exi_138)
    unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem algebraic_dependence_condition_holds : algebraic_dependence_condition_1 := fun hH hΦ hB _ hP hR => polynomial_condition_of_finite_family hH hΦ hB hP hR

end w_arith.E.finsupp_integer_weight_compatibility
