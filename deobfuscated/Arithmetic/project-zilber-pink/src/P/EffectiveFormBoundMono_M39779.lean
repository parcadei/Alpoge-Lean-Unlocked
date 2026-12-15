import P.PolynomialLogHeightBound_M33156
import P.FinprodLeOne_M04040

noncomputable section
namespace w_arith.FieldPointFunctor.polynomial_log_height_bound
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.V.Bounded_1 (homogenize_to_degree homogenize_to_degree_is_homogeneous eval_homogenize_one
  mul_height_bound_map_int)
open Fintype (card)

section h_arg_6098

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem sum_abs_coeff_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeff_norm_sub_le_1 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_abs_coeff_eq_sum_of_support_subset (P - Q) (support_sub σ P Q),
    sum_abs_coeff_eq_sum_of_support_subset P Finset.subset_union_left, sum_abs_coeff_eq_sum_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem sum_nat_abs_coeff_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_abs_coeff_eq_sum_of_support_subset (P + Q) support_add,
    sum_abs_coeff_eq_sum_of_support_subset P Finset.subset_union_left, sum_abs_coeff_eq_sum_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem coeff_norm_sum_le_1 {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_norm_sum_mul_variable {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem bounded_mul_var_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g Q) (i : σ) : Bounded_1 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (coeff_norm_sub_le_1 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [coeff_norm_sum_mul_variable, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem abs_coeff_homogenize_le {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : Bounded_1 g P) :
    ∑ s ∈ (homogenize_to_degree g P).support, |((homogenize_to_degree g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have h_loc_5629 : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have log_height_nat_cast_le_finrank_mul : ∑ s ∈ (homogenize_to_degree g P).support, ((homogenize_to_degree g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (coeff_norm_sum_le_1 _ _).trans ?_
    simp only [h_loc_5629]
    exact hP.2
  calc ∑ s ∈ (homogenize_to_degree g P).support, |((homogenize_to_degree g P).coeff s : ℝ)|
      = ((∑ s ∈ (homogenize_to_degree g P).support, ((homogenize_to_degree g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast log_height_nat_cast_le_finrank_mul

end h_arg_6098

section Quotients

variable {σ ν κ F : Type} [Field F]

def exists_realization_with_prescribed_basis : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem injective_coordinate_index : Function.Injective (exists_realization_with_prescribed_basis : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def exists_countable_compatible_extension {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem compatible_extension_comp_realization {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    exists_countable_compatible_extension x u ∘ exists_realization_with_prescribed_basis = x :=
  funext fun l => by cases l <;> rfl

theorem aeval_rename_extension (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (exists_countable_compatible_extension x u) (rename exists_realization_with_prescribed_basis P) = aeval x P := by
  rw [aeval_rename, compatible_extension_comp_realization]

theorem eval_partial_derivative_after_rename (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (exists_countable_compatible_extension x u) (pderiv (exists_realization_with_prescribed_basis l) (rename exists_realization_with_prescribed_basis P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename injective_coordinate_index, aeval_rename_extension]

theorem derivative_rename_fresh_variable (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (exists_realization_with_prescribed_basis : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [exists_realization_with_prescribed_basis] at hl

theorem eval_pderiv_rename_sum [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, exists_countable_compatible_extension v v' l * aeval (exists_countable_compatible_extension x u) (pderiv l (rename exists_realization_with_prescribed_basis P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, derivative_rename_fresh_variable, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (eval_partial_derivative_after_rename x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (eval_partial_derivative_after_rename x u (.inr j) P))

def auxiliary_polynomial_family (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename exists_realization_with_prescribed_basis (ρ i))
    fun k => rename exists_realization_with_prescribed_basis (q k) * X (.inr (.inr k)) - rename exists_realization_with_prescribed_basis (p k)

theorem polynomial_tangent_transfer [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : Tangent_1 ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    Tangent_1 (auxiliary_polynomial_family ρ p q) (exists_countable_compatible_extension x u) fun s => exists_countable_compatible_extension (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_rename_extension x u _).trans (hT.1 i)
    · simp only [auxiliary_polynomial_family, Sum.elim_inr, map_sub, map_mul, aeval_rename_extension, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (exists_countable_compatible_extension x u) (pderiv (.inr j) (auxiliary_polynomial_family ρ p q i))
    have h_loc_5274 : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact eval_partial_derivative_after_rename x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, auxiliary_polynomial_family, derivative_rename_fresh_variable]
    have h_loc_5346 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, auxiliary_polynomial_family, derivative_rename_fresh_variable, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_rename_extension]
    rw [← Matrix.fromBlocks_toBlocks M, h_loc_5274, h12, h_loc_5346, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (eval_pderiv_rename_sum x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (exists_countable_compatible_extension x u) (pderiv l (auxiliary_polynomial_family ρ p q (.inr k))) =
          aeval (exists_countable_compatible_extension x u) (pderiv l (rename exists_realization_with_prescribed_basis (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (exists_countable_compatible_extension x u) (pderiv l (rename exists_realization_with_prescribed_basis (p k))) := by
        intro l
        simp only [auxiliary_polynomial_family, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (exists_countable_compatible_extension x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_rename_extension, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [exists_countable_compatible_extension, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        eval_pderiv_rename_sum]
      simp only [exists_countable_compatible_extension, Sum.elim_inr]
      linear_combination h

end Quotients

end w_arith.FieldPointFunctor.polynomial_log_height_bound
