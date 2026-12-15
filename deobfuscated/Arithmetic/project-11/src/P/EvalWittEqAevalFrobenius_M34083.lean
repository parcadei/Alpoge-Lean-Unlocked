import P.MemWeightFiltrationOfTotalDegree_M27940
import P.ExistsDenominatorOfPolynomialRelation_M70909
import P.FinProdMemWeightFiltrationMul_M76741
import P.UpInjective_M21827
import P.ExistsHomogeneousExtension_M23914

noncomputable section
namespace ExplicitBounds_1.ArithmeticPolynomials.WittPolynomials

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open ExplicitBounds_1.height_bound_with_error.is_adapted_family (polynomial_relation_index auxiliary_relation_polynomial witt_component_hom witt_component_eq_frobenius eval_support_polynomial_2)

def witt_rational_substitution (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    WittCoordinateLift p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (Pol_101 K fun _ : polynomial_relation_index α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => exists_universal_support_polynomial p (fun _ : polynomial_relation_index α β μ × Fin d => n) K (l, q.2))
    (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1)

def sum_index_at {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → polynomial_relation_index α β μ × Fin d :=
  fun l => (.inl l, i)

theorem sum_index_injective {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (sum_index_at (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem ghost_relation_mem_associated_submodule (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (witt_component_hom K m) (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1))) ∈
      w_arith.associated_submodule_2 p K (m + 1) k (witt_rational_substitution p K (m + 1) den num e u a E mon) := by
  have he : (witt_rational_substitution p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (witt_component_hom K m) (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← witt_component_eq_frobenius]
    exact eval_support_polynomial_2 m (fun l => (l, q.2)) _
  rw [← he]
  exact weighted_order_bound.constant_power_mem_submodule m _ k q hk

theorem coordinate_product_bound (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K
                (rename (fun l => sum_index_at (μ := μ) i (Sum.inl l)) (map (witt_component_hom K m) (den i))) ∈
      w_arith.associated_submodule_2 p K (m + 1) k (witt_rational_substitution p K (m + 1) den num e u a E mon) := by
  simpa only [auxiliary_relation_polynomial, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, sum_index_at] using
    ghost_relation_mem_associated_submodule den num e u a E mon m k hk (.inr (.inl false), i)

theorem coordinate_power_product_bound (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      w_arith.associated_submodule_2 p K (m + 1) k (witt_rational_substitution p K (m + 1) den num e u a E mon) := by
  simpa only [auxiliary_relation_polynomial, map_sub, map_mul, map_pow, map_X, rename_X] using
    ghost_relation_mem_associated_submodule den num e u a E mon m k hk (.inr (.inl true), i)

theorem parameter_coordinate_bound (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K
                  (rename (fun s => sum_index_at (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                disjoint_average_norm_dist_bounds p (fun _ : polynomial_relation_index α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      w_arith.associated_submodule_2 p K (m + 1) k (witt_rational_substitution p K (m + 1) den num e u a E mon) := by
  simpa only [auxiliary_relation_polynomial, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, sum_index_at] using
    ghost_relation_mem_associated_submodule den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem rename_universal_support_polynomial {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).toRingHom (exists_universal_support_polynomial p (fun _ : σ => n) K s) =
      exists_universal_support_polynomial p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [exists_universal_support_polynomial, IntegralPolynomialModel.torus_approximation_of_linear_maps, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [exists_universal_support_polynomial, h]

omit [CharP K p] in
private theorem witt_map_eval_eq_eval {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact rename_universal_support_polynomial n e (y l)

omit [CharP K p] in
theorem mapped_relation_evaluation (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n (sum_index_at (μ := μ) i)).toRingHom
        (IntegralPolynomialModel.right_witt_coordinate_lift p K n (den i) (num i) l) =
      witt_rational_substitution p K n den num e u a E mon (.inl l, i) := by
  simp only [IntegralPolynomialModel.right_witt_coordinate_lift, witt_rational_substitution, IntegralPolynomialModel.witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, witt_map_eval_eq_eval, rename_universal_support_polynomial, auxiliary_relation_polynomial, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, sum_index_at]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem map_torus_approximation (n k : ℕ) (h_loc_22416 : IntegralPolynomialModel.witt_submodule_map_le_of_injective p K n) (i : Fin d) :
    (w_arith.associated_submodule_2 p K n k (IntegralPolynomialModel.right_witt_coordinate_lift p K n (den i) (num i))).map
        (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n (sum_index_at (μ := μ) i)).toLinearMap ≤
      w_arith.associated_submodule_2 p K n k (witt_rational_substitution p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (h_loc_22416 (sum_index_at i) (sum_index_injective i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [mapped_relation_evaluation den num e u a E mon n i l]

omit [CharP K p] in
theorem torus_approximation_sum_index (n : ℕ) (h_loc_22416 : IntegralPolynomialModel.witt_submodule_map_le_of_injective p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    IntegralPolynomialModel.torus_approximation_of_linear_maps p K n (sum_index_at (μ := μ) i) (disjoint_average_norm_dist_bounds p _ K (rename g P)) =
      disjoint_average_norm_dist_bounds p _ K (rename (fun x => sum_index_at (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(h_loc_22416 (sum_index_at i) (sum_index_injective i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem eval_witt_eq_aeval_frobenius (m : ℕ) {ι : Type} (x : WittCoordinateLift p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [disjoint_average_norm_dist_bounds, aeval_X]
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem witt_eval_frobenius (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (witt_component_hom K m) P) := by
  rw [← witt_component_eq_frobenius, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_eq_sum_monomials {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_monic_17 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_monic_17 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end ExplicitBounds_1.ArithmeticPolynomials.WittPolynomials
