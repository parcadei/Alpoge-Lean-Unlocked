import P.ExistsSimultaneousValuationWitness_M02833

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial

theorem finite_place_sum_product {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, finite_place_sum T (f x) D B) (hn : s.card ≤ n) : finite_place_sum T (s.map f).prod (n * D) (B ^ n) := by
  refine finite_place_sum.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (finite_place_sum.tendsto_of_flat_valuation_transfer : finite_place_sum T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem symmetric_vanishing_criterion (h3 : binary_cubic_covariant) (h4 : valuation_absolute_value_bound_2) : eliminant_differential_continuity_condition := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (matrix_submodule T) L := normal_extension
  have hi : IsIntegral (matrix_submodule T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, valuation_bound_polynomial_eval, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (matrix_submodule T) u).map (algebraMap (matrix_submodule T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have BoundedMatrixComparison : P.natDegree = finrank_adjoin_le_card_of_galois_labels T u := by rw [hP, natDegree_map]; rfl
  have projections_preserve_neg_eigenspace : P.roots.card ≤ finrank_adjoin_le_card_of_galois_labels T u := BoundedMatrixComparison ▸ card_roots' P
  have h_loc_17850 : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have nonvanishing_on_closed_ball_of_preconnected : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, finite_place_sum T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := matrix_submodule T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.algebraic_adjoin_of_dimension_gap g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, finite_place_sum T (P.derivative.eval x) (finrank_adjoin_le_card_of_galois_labels T u * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact finite_place_sum_product h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).fg_adjoin_and_is_transcendence_basis (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans projections_preserve_neg_eigenspace)
  have h_loc_6765 : abs_val_form_le T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, finite_place_sum T (s.map P.derivative.eval).prod (finrank_adjoin_le_card_of_galois_labels T u ^ 2 * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T u ^ 2) := by
    intro s hs
    have := finite_place_sum_product (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans projections_preserve_neg_eigenspace)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : eval_int_mv_polynomial T (resultant p p.derivative (finrank_adjoin_le_card_of_galois_labels T u) (finrank_adjoin_le_card_of_galois_labels T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (finrank_adjoin_le_card_of_galois_labels T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, BoundedMatrixComparison] at this
    rw [← resultant_map_map, ← derivative_map, valuation_bound_polynomial_eval, ← hP, this]
  refine ⟨h_loc_6765 ▸ hd u nonvanishing_on_closed_ball_of_preconnected, resultant p p.derivative (finrank_adjoin_le_card_of_galois_labels T u) (finrank_adjoin_le_card_of_galois_labels T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact h_loc_17850.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ aeval_mem_of_integral_coeffs (matrix_submodule T) (mem_matrix_submodule T) _) (hm _ le_rfl)
    rwa [← eval_int_mv_polynomial_injective hT.1 (e.trans hΔ.symm)]
  · rw [h_loc_6765]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) nonvanishing_on_closed_ball_of_preconnected).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (eval_int_mv_polynomial_injective hT.1) (hq.trans valuation_bound_polynomial_eval.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ finrank_adjoin_le_card_of_galois_labels T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end SiegelGeometry.scalar_extension_condition_1
