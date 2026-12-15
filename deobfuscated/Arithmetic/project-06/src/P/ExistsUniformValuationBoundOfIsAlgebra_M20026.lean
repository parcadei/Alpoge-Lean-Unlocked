module

public import P.ExistsBoundAfterMatrixMap_M00506
import Q.ExistsDualCoordinateExpansion_M09019

@[expose] public section

open Finset Filter Topology

namespace Ari_102.bombieri_lang_height_hypothesis

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def AuxiliaryPolynomialBounds (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  BasedComparisonFamily S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem based_comparison_of_card_eq {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    BasedComparisonFamily (finite_product_integrality (A := A) (univ : Finset V)) (finite_product_integrality (A := Fin J) univ) :=
  BasedComparisonFamily.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [finite_product_integrality]

theorem AuxiliaryPolynomialBounds.comparison_family_of_integral_generators {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) : AuxiliaryPolynomialBounds J S T :=
  h.trans ((based_comparison_of_card_eq hA).exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix T))

theorem AuxiliaryPolynomialBounds.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : BasedComparisonFamily S' S)
    (h : AuxiliaryPolynomialBounds J S T) : AuxiliaryPolynomialBounds J S' T := h'.trans h

theorem AuxiliaryPolynomialBounds.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxiliaryPolynomialBounds J S T)
    (h' : BasedComparisonFamily T T') : AuxiliaryPolynomialBounds J S T' := h.trans ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators h')

protected theorem AuxiliaryPolynomialBounds.exists_bounded_integer_kernel_generators {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : AuxiliaryPolynomialBounds J S T) (h' : AuxiliaryPolynomialBounds J' S' T') : AuxiliaryPolynomialBounds (J * J') (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  refine AuxiliaryPolynomialBounds.comparison_family_of_integral_generators (A := Fin J × Fin J') (by simp) ((BasedComparisonFamily.exists_bounded_integer_kernel_generators h h').trans ?_)
  refine BasedComparisonFamily.trans (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (finite_product_integrality (A := Fin J') univ)) (exists_bounded_integer_kernel_generators T T')) ?_
    ((rational_weight_compatibility_product univ).1.exists_residue_specialization.exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix _))
  exact BasedComparisonFamily.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [exists_bounded_integer_kernel_generators]; ring

protected theorem AuxiliaryPolynomialBounds.exists_uniform_valuation_bound_of_is_algebraic {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxiliaryPolynomialBounds J S T) (n : ℕ) :
    AuxiliaryPolynomialBounds (J ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  AuxiliaryPolynomialBounds.comparison_family_of_integral_generators (A := Fin n → Fin J) (by simp) <| (BasedComparisonFamily.exists_uniform_valuation_bound_of_is_algebraic h n).trans <| (configuration_weight_shift _ _ n).1.exists_residue_specialization.trans <|
    (finite_product_weight_compatibility univ n).1.exists_residue_specialization.exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix _)

theorem AuxiliaryPolynomialBounds.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    AuxiliaryPolynomialBounds (Fintype.card (∀ v, X v)) S T := by
  classical
  refine AuxiliaryPolynomialBounds.comparison_family_of_integral_generators (A := ∀ v, X v) rfl ((BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : BasedComparisonFamily (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := BasedComparisonFamily.product_comparison_of_ne_zero (fun _ _ => 1) hT
  refine BasedComparisonFamily.trans (T := exists_bounded_integer_kernel_generators (finite_product_integrality (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators one)
  exact BasedComparisonFamily.sub' (fun _ a => (a, ())) fun x => by simp [exists_bounded_integer_kernel_generators]

theorem based_comparison_push_id (S : (∀ v, X v) → ℚ) : BasedComparisonFamily S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact BasedComparisonFamily.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem based_comparison_of_push_id (S : (∀ v, X v) → ℚ) : BasedComparisonFamily (push id S) S := BasedComparisonFamily.sub' (fun v z => z v) fun _ => rfl

theorem expression_bound_push [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) {φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V → ℝ} (hφ : FiniteModularCombinatorics.GermExpressionBound φ) :
    φ (FiniteModularCombinatorics.first_factor_relation_of_product (push id S)) ≤ φ (FiniteModularCombinatorics.first_factor_relation_of_product (push id T)) := by
  obtain ⟨F, hF⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hφ
  have exh_100 := h F
  rw [hF, hF] at exh_100
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 (id : V → V))
  have hT := hφ.one_le_log_norm_discr_sum _ t ht
  rcases (hφ.nonneg_of_invariant_approximation (FiniteModularCombinatorics.first_factor_relation_of_product (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 exh_100

theorem exists_tensor_power_bound_of_monotone [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic (m * k) S) (exists_uniform_valuation_bound_of_is_algebraic (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (siegel_pow_ne_zero (push_ne_zero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, blo_104, R, hR, hsum⟩ := FiniteModularCombinatorics.exists_dual_coordinate_expansion (FiniteModularCombinatorics.exists_uniform_valuation_bound_of_is_algebraic k (push id S)) (FiniteModularCombinatorics.exists_uniform_valuation_bound_of_is_algebraic k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg_of_invariant_approximation _) (expression_bound_push h0 h hφ) k
  refine ⟨m, J, hm, blo_104, ?_⟩
  have local_orbit_comparison : AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic k (push id S))) (exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic k (push id T))) := by
    have := BasedComparisonFamily.pol_100 (S := R) (T := exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (local_orbit_comparison.left ((mul_le_pow_add S m k).1.exists_residue_specialization.trans (((based_comparison_push_id S).exists_uniform_valuation_bound_of_is_algebraic k).exists_uniform_valuation_bound_of_is_algebraic m))).right
    ((((based_comparison_of_push_id T).exists_uniform_valuation_bound_of_is_algebraic k).exists_uniform_valuation_bound_of_is_algebraic m).trans (mul_le_pow_add T m k).2.exists_residue_specialization)

theorem AuxiliaryPolynomialBounds.auxiliary_polynomial_bounds_pow [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic N S) (exists_uniform_valuation_bound_of_is_algebraic N T)) (l r : ℕ) :
    AuxiliaryPolynomialBounds (J ^ l * Fintype.card (∀ v, X v) ^ r) (exists_uniform_valuation_bound_of_is_algebraic (l * N + r) S) (exists_uniform_valuation_bound_of_is_algebraic (l * N + r) T) :=
  ((((h.exists_uniform_valuation_bound_of_is_algebraic l).left (mul_le_pow_add S l N).1.exists_residue_specialization).right (mul_le_pow_add T l N).2.exists_residue_specialization).exists_bounded_integer_kernel_generators ((AuxiliaryPolynomialBounds.card S h0).exists_uniform_valuation_bound_of_is_algebraic r)).left
    (matrix_pow_prod_add_single S _ r).1.exists_residue_specialization |>.right (matrix_pow_prod_add_single T _ r).2.exists_residue_specialization

theorem auxiliary_product_pow_le_exp {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (blo_104 : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left blo_104 l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem eventually_exists_subexp_index [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have com_109 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, blo_104, hcov⟩ := exists_tensor_power_bound_of_monotone h0 h k
  set c := Fintype.card (∀ v, X v)
  have h_mem_588 : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [h_mem_588] with n hn
  have height_ratio_le : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, height_ratio_le ▸ hcov.auxiliary_polynomial_bounds_pow h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := auxiliary_product_pow_le_exp (l := n / (m * k)) hk blo_104 (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 com_109)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end Ari_102.bombieri_lang_height_hypothesis
