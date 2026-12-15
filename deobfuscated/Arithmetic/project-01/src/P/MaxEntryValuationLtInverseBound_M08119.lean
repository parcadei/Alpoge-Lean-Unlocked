import P.BlockNormalForm_M16881
import P.ExistsExponentialCountingParameters_M18120
set_option autoImplicit false

noncomputable section

open MvPolynomial Matrix

namespace SmoothHypersurfaces_1.EffectiveForm_1

namespace half_support_integral
variable {n d : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem eval_subst_eq_nested_eval (h : Matrix (Fin n) (Fin n) L) (x : Fin n → L) (G : MvPolynomial (Fin n) L) :
    eval x (subst h G) = eval (h *ᵥ x) G := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | mul_X p j a =>
    rw [map_mul, map_mul, map_mul, a, aeval_X, eval_X, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, eval_C, eval_X]

theorem exists_primitive_residue_multiple {F : MvPolynomial (Fin n) L} (g : iterated_derivative_bound O F) (x : Fin n → L) (u : ∀ i, x i ∈ O) {i : Fin n} (v : x i = 1) :
    1 ≤ O.valuation (eval x F) ∨ ∃ j, 1 ≤ O.valuation (eval x (pderiv j F)) := by
  obtain ⟨F₀, rfl, cont_diff_at_smul_fderiv_apply⟩ := g
  let y : Fin n → O := fun i => ⟨x i, u i⟩
  have r : ∀ P : MvPolynomial (Fin n) O, O.valuation (eval (O.subtype ∘ y) (map O.subtype P)) < 1 →
      eval₂ (IsLocalRing.residue O) (IsLocalRing.residue O ∘ y) P = 0 := fun P p => by
    rw [eval_map, ← eval₂_comp] at p
    rw [← eval₂_comp, IsLocalRing.residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff _).2 p
  refine by_contra fun c => ?_
  have z := cont_diff_at_smul_fderiv_apply _ _ _ (r F₀ (not_le.1 fun l => c (Or.inl l))) fun j => r _ (not_le.1 fun l => c (Or.inr ⟨j, by
    rw [pderiv_map]
    exact l⟩))
  have e : y i = 1 := Subtype.ext v
  have := congrFun z i
  rw [Function.comp_apply, e, map_one] at this
  exact one_ne_zero this

theorem max_101 (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {G : MvPolynomial (Fin n) L} (hG : G.IsHomogeneous d) (d3 : 3 ≤ d) (c : iterated_derivative_bound O G)
    {g h : Matrix (Fin n) (Fin n) L} (e : h * g = 1) (g_of_lefschetz_and_symmetric_operators : iterated_derivative_bound O (subst h G)) {p : Fin n × Fin n}
    (homogeneous_relation_matrix : ∀ i j, O.valuation (g i j) ≤ O.valuation (g p.1 p.2)) {μ : O.ValueGroup} (b : ∀ i j, O.valuation (h i j) ≤ μ)
    (p1 : 1 < O.valuation (g p.1 p.2)) : O.valuation (g p.1 p.2) < μ := by
  have p0 : 0 < O.valuation (g p.1 p.2) := zero_lt_one.trans p1
  have t0 : g p.1 p.2 ≠ 0 := (O.valuation.ne_zero_iff).1 p0.ne'
  have cG : ∀ α, G.coeff α ∈ O := fun α => by
    obtain ⟨G₀, rfl, _⟩ := c
    rw [coeff_map]
    exact (G₀.coeff α).2
  have l : ∀ i, O.valuation ((h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) i) ≤ (O.valuation (g p.1 p.2))⁻¹ := fun i => by
    have : (h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) i = (h * g) i p.2 * (g p.1 p.2)⁻¹ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [this, e, map_mul, map_inv₀, Matrix.one_apply]
    refine mul_le_of_le_one_left' ?_
    split_ifs
    · exact (map_one _).le
    · exact (map_zero _).trans_le zero_le_one
  have ist_101 : (O.valuation (g p.1 p.2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  rcases exists_primitive_residue_multiple O g_of_lefschetz_and_symmetric_operators (fun i => g i p.2 * (g p.1 p.2)⁻¹) (fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (homogeneous_relation_matrix _ _) p0.le)) (i := p.1) (mul_inv_cancel₀ t0) with q | ⟨j, q⟩
  · rw [eval_subst_eq_nested_eval] at q
    exact absurd (q.trans (multivariate_polynomial_condition_29.bound O hG cG l)) (not_le.2 (pow_lt_one₀ (inv_pos.2 p0).le ist_101 (by omega)))
  · rw [(exists_subst_hom_preserving_constant n L G).2.2.2.2.2.2.2.1] at q
    have w : 1 ≤ μ * (O.valuation (g p.1 p.2))⁻¹ ^ (d - 1) := q.trans (O.valuation.map_sum_le fun i _ => by
      rw [map_mul]
      refine mul_le_mul' (b i j) (multivariate_polynomial_condition_29.bound O hG.pderiv (fun α => ?_) l)
      rw [coeff_pderiv]
      exact mul_mem (cG _) (add_mem (natCast_mem O _) (one_mem O)))
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos p0 _), one_mul] at w
    exact (lt_self_pow₀ p1 (by omega)).trans_le w

end half_support_integral

theorem block_normal_form_of_extension : substitution_and_coefficient_derivation_laws → BlockNormalForm := by
  intro exists_subst_hom_preserving_constant n d L _ O F g d3 hF pol_113 polynomial_coordinate_error i j
  have : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation (g.val p.1 p.2)
  obtain ⟨q, hq⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation ((g⁻¹).val p.1 p.2)
  have a := half_support_integral.max_101 O exists_subst_hom_preserving_constant ((exists_subst_hom_preserving_constant n L F).2.2.1 g.val d hF) d3 polynomial_coordinate_error g.inv_mul
    (by rwa [(exists_subst_hom_preserving_constant n L F).2.1, g.mul_inv, (exists_subst_hom_preserving_constant n L F).1]) (fun i j => hp (i, j)) fun i j => hq (i, j)
  have b := half_support_integral.max_101 O exists_subst_hom_preserving_constant hF d3 pol_113 g.mul_inv polynomial_coordinate_error (fun i j => hq (i, j)) fun i j => hp (i, j)
  exact ⟨(O.valuation_le_one_iff _).1 ((hp (i, j)).trans (not_lt.1 fun c => lt_asymm (a c) (b (c.trans (a c))))),
    (O.valuation_le_one_iff _).1 ((hq (i, j)).trans (not_lt.1 fun c => lt_asymm (b c) (a (c.trans (b c)))))⟩

end SmoothHypersurfaces_1.EffectiveForm_1
