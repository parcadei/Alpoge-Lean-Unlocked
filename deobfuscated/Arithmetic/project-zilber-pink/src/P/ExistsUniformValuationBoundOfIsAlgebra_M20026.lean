module

public import P.ExistsBoundAfterMatrixMap_M00506
import Q.ExistsDualCoordinateExpansion_M09019

@[expose] public section

open Finset Filter Topology

namespace Ari_102.bombieri_lang_height_hypothesis

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def AuxiliaryPolynomialBounds (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  BasedComparisonFamily S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) T)

theorem AuxiliaryPolynomialBounds.comparison_family_of_integral_generators {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) :
    AuxiliaryPolynomialBounds J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (BasedComparisonFamily.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [exists_bounded_integer_kernel_generators, finite_product_integrality])

theorem AuxiliaryPolynomialBounds.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : BasedComparisonFamily S' S) (h : AuxiliaryPolynomialBounds J S T) : AuxiliaryPolynomialBounds J S' T := h'.trans h

theorem AuxiliaryPolynomialBounds.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : AuxiliaryPolynomialBounds J S T) (h' : BasedComparisonFamily T T') : AuxiliaryPolynomialBounds J S T' := h.trans ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators h')

protected theorem AuxiliaryPolynomialBounds.exists_bounded_integer_kernel_generators {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxiliaryPolynomialBounds J S T) (h' : AuxiliaryPolynomialBounds J' S' T') :
    AuxiliaryPolynomialBounds (J * J') (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  refine AuxiliaryPolynomialBounds.comparison_family_of_integral_generators (A := Fin J × Fin J') (by simp) <| (BasedComparisonFamily.exists_bounded_integer_kernel_generators h h').trans <|
    BasedComparisonFamily.trans ?_ ((rational_weight_compatibility_product univ).1.exists_residue_specialization.exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix (exists_bounded_integer_kernel_generators T T')))
  exact BasedComparisonFamily.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [exists_bounded_integer_kernel_generators]; ring

protected theorem AuxiliaryPolynomialBounds.exists_uniform_valuation_bound_of_is_algebraic {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxiliaryPolynomialBounds J S T)
    (n : ℕ) : AuxiliaryPolynomialBounds (J ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  AuxiliaryPolynomialBounds.comparison_family_of_integral_generators (A := Fin n → Fin J) (by simp) <| (BasedComparisonFamily.exists_uniform_valuation_bound_of_is_algebraic h n).trans <|
    (configuration_weight_shift _ _ n).1.exists_residue_specialization.trans ((finite_product_weight_compatibility univ n).1.exists_residue_specialization.exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix _))

theorem AuxiliaryPolynomialBounds.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    AuxiliaryPolynomialBounds (Fintype.card (∀ v, X v)) S T := by
  classical
  refine AuxiliaryPolynomialBounds.comparison_family_of_integral_generators rfl <| (BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover S id fun x _ => ⟨x, rfl⟩).trans <|
    BasedComparisonFamily.trans ?_ ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators (BasedComparisonFamily.product_comparison_of_ne_zero (fun _ (_ : Unit) => 1) hT))
  exact BasedComparisonFamily.sub' (fun _ a => (a, ())) fun _ => by simp [exists_bounded_integer_kernel_generators]

theorem based_comparison_push_id (S : (∀ v, X v) → ℚ) : BasedComparisonFamily S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact BasedComparisonFamily.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem based_comparison_of_push_id (S : (∀ v, X v) → ℚ) : BasedComparisonFamily (push id S) S :=
  BasedComparisonFamily.sub' (fun v z => z v) fun _ => rfl

theorem expression_bound_push [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) {φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V → ℝ}
    (hφ : FiniteModularCombinatorics.GermExpressionBound φ) : φ (FiniteModularCombinatorics.first_factor_relation_of_product (push id S)) ≤ φ (FiniteModularCombinatorics.first_factor_relation_of_product (push id T)) := by
  obtain ⟨F, hF⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 id)
  have h1 := hφ.one_le_log_norm_discr_sum _ t ht
  rcases (hφ.nonneg_of_invariant_approximation (FiniteModularCombinatorics.first_factor_relation_of_product (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem exists_tensor_power_bound_of_monotone [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic (m * k) S) (exists_uniform_valuation_bound_of_is_algebraic (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (siegel_pow_ne_zero (push_ne_zero h0 id) k)
  obtain ⟨m, J, hm, blo_104, R, hR, hS⟩ := FiniteModularCombinatorics.exists_dual_coordinate_expansion (FiniteModularCombinatorics.exists_uniform_valuation_bound_of_is_algebraic k (push id S))
    (FiniteModularCombinatorics.exists_uniform_valuation_bound_of_is_algebraic k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg_of_invariant_approximation _) (expression_bound_push h0 h hφ) k
  refine ⟨m, J, hm, blo_104, AuxiliaryPolynomialBounds.left ((mul_le_pow_add S m k).1.exists_residue_specialization.trans (((based_comparison_push_id S).exists_uniform_valuation_bound_of_is_algebraic k).exists_uniform_valuation_bound_of_is_algebraic m))
    (AuxiliaryPolynomialBounds.right ?_ ((((based_comparison_of_push_id T).exists_uniform_valuation_bound_of_is_algebraic k).exists_uniform_valuation_bound_of_is_algebraic m).trans (mul_le_pow_add T m k).2.exists_residue_specialization))⟩
  have := BasedComparisonFamily.pol_100 (T := exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic k (push id T))) hR
  rwa [← hS] at this

theorem AuxiliaryPolynomialBounds.auxiliary_polynomial_bounds_pow [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic N S) (exists_uniform_valuation_bound_of_is_algebraic N T)) (l r : ℕ) :
    AuxiliaryPolynomialBounds (J ^ l * Fintype.card (∀ v, X v) ^ r) (exists_uniform_valuation_bound_of_is_algebraic (l * N + r) S) (exists_uniform_valuation_bound_of_is_algebraic (l * N + r) T) :=
  AuxiliaryPolynomialBounds.left (matrix_pow_prod_add_single S _ r).1.exists_residue_specialization <| AuxiliaryPolynomialBounds.right (.exists_bounded_integer_kernel_generators (AuxiliaryPolynomialBounds.left (mul_le_pow_add S l N).1.exists_residue_specialization <|
    AuxiliaryPolynomialBounds.right (h.exists_uniform_valuation_bound_of_is_algebraic l) (mul_le_pow_add T l N).2.exists_residue_specialization) ((AuxiliaryPolynomialBounds.card S h0).exists_uniform_valuation_bound_of_is_algebraic r)) (matrix_pow_prod_add_single T _ r).2.exists_residue_specialization

theorem auxiliary_product_pow_le_exp {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (blo_104 : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 blo_104).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem eventually_exists_subexp_index [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ AuxiliaryPolynomialBounds J (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, blo_104, hc⟩ := exists_tensor_power_bound_of_monotone h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.auxiliary_polynomial_bounds_pow h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (auxiliary_product_pow_le_exp hk blo_104 (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end Ari_102.bombieri_lang_height_hypothesis
