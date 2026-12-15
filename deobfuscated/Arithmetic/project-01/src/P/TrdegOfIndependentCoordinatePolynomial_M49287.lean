import P.ExistsMonicDivisionDegreeBound_M21288
import P.FgAdjoinAndIsTranscendenceBasis_M38759
set_option autoImplicit false

namespace UniformBounds_1.ParameterFiberCharts
open Finset Function ValuedFieldExtensions_3.Val ValuedFieldExtensions_3.DifferentialGeneratingSystem.J MvPolynomial
variable {k L ι σ : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {a b : L}

def FiniteEvaluationScheme [Fintype ι] (e : ι → L) (a : L) : Prop := ∃ A : ι → ℤ, a = ∏ j, e j ^ A j
section
variable [Fintype ι] {e : ι → L}
theorem FiniteEvaluationScheme.mul (n : ∀ j, e j ≠ 0) : FiniteEvaluationScheme e a → FiniteEvaluationScheme e b → FiniteEvaluationScheme e (a * b) := by
  rintro ⟨A, rfl⟩ ⟨B, rfl⟩
  exact ⟨A + B, by simp only [Pi.add_apply, zpow_add₀ (n _), prod_mul_distrib]⟩
theorem FiniteEvaluationScheme.adjoin_zpow_and_map (m : ℤ) : FiniteEvaluationScheme e a → FiniteEvaluationScheme e (a ^ m) := by
  rintro ⟨A, rfl⟩
  exact ⟨fun j => A j * m, by simp only [zpow_mul, prod_zpow]⟩
theorem FiniteEvaluationScheme.gen (i : ι) : FiniteEvaluationScheme e (e i) := by
  classical
  exact ⟨Pi.single i 1, ((prod_eq_single i (fun j _ n => by rw [Pi.single_eq_of_ne n, zpow_zero]) (by simp)).trans (by simp)).symm⟩
theorem FiniteEvaluationScheme.trdeg_of_independent_coordinate_polynomials [Fintype σ] {f : σ → L} (n : ∀ j, e j ≠ 0) (h : ∀ i, FiniteEvaluationScheme e (f i)) : FiniteEvaluationScheme f a → FiniteEvaluationScheme e a := by
  rintro ⟨A, rfl⟩
  exact prod_induction _ (FiniteEvaluationScheme e) (fun _ _ => FiniteEvaluationScheme.mul n) ⟨0, by simp⟩ fun i _ => (h i).adjoin_zpow_and_map _
end

theorem split (t : ValuedFieldExtensions_3.Val.Top O a) (H : Finset L) (hH : ∀ h ∈ H, h ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → L), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ ∏ j, e j = a ∧ ∀ h ∈ H, FiniteEvaluationScheme e h := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => a, fun _ => ⟨t.1, (O.valuation_le_one_iff _).1 t.2.1.le⟩, by simp, by simp⟩
  | insert h H _ ih =>
    obtain ⟨ι, _, e, p, q, r⟩ := ih fun h m => hH h (mem_insert_of_mem m)
    have h0 := hH h (mem_insert_self _ _)
    obtain ⟨j, -, l⟩ := univ.exists_min_image (fun j => O.valuation (e j)) (nonempty_iff_ne_empty.2 fun z => t.2.1.ne (by
      rw [← q, z, prod_empty, map_one]))
    obtain ⟨μ, u, v⟩ := (t.reindex_bounded_family (p j).1 (by rw [← q, map_prod]; exact pow_card_le_prod _ _ _ l)).exists_uniform_rational_height_bound h0
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / e j ^ μ := ⟨_, rfl⟩
    have z0 := zpow_ne_zero μ (p j).1
    have family_projection_1 : ρ ≠ 0 := hρ ▸ div_ne_zero h0 z0
    rw [← hρ] at u v
    have p' : ∀ o : Option ι, o.elim ρ (update e j (e j / ρ)) ≠ 0 ∧ o.elim ρ (update e j (e j / ρ)) ∈ O := Option.forall.2 ⟨⟨family_projection_1, u⟩,
      (forall_update_iff e fun _ x => x ≠ 0 ∧ x ∈ O).2 ⟨⟨div_ne_zero (p j).1 family_projection_1, v⟩, fun i _ => p i⟩⟩
    have n := fun o => (p' o).1
    have g := FiniteEvaluationScheme.gen (e := fun o : Option ι => o.elim ρ (update e j (e j / ρ)))
    refine ⟨Option ι, inferInstance, _, p', ?_, ?_⟩
    · simp only [Fintype.prod_option, Option.elim]
      rw [prod_update_of_mem (mem_univ j), ← mul_assoc, mul_div_cancel₀ _ family_projection_1, ← q, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j)]
    have g' : ∀ i, FiniteEvaluationScheme (fun o : Option ι => o.elim ρ (update e j (e j / ρ))) (e i) := fun i => by
      by_cases c : i = j
      · have e1 : ρ * update e j (e j / ρ) j = e i := by rw [update_self, mul_div_cancel₀ _ family_projection_1, c]
        exact e1 ▸ FiniteEvaluationScheme.mul n (g none) (g (some j))
      · exact update_of_ne c (e j / ρ) e ▸ g (some i)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun h m => (r h m).trdeg_of_independent_coordinate_polynomials n g'⟩
    have e2 : e j ^ μ * ρ = h := by rw [hρ, mul_div_cancel₀ h z0]
    exact e2 ▸ FiniteEvaluationScheme.mul n ((g' j).adjoin_zpow_and_map μ) (g none)

variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k L L} {u z : σ → L}
theorem stacked_period_matrix_action (d : Derivation k L L) (Q : MvPolynomial σ k) : d (aeval u Q) = ∑ j, aeval u (pderiv j Q) • d (u j) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum, mul_assoc]
    simp [apply_ite]
theorem derivation_eval_pderiv (Q : MvPolynomial σ k) (i : σ) : eval_complexity_bound D (update u i (aeval u Q)) = aeval u (pderiv i Q) * eval_complexity_bound D u := by
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun s t => ?_)) (Matrix.det_updateCol_sum (Matrix.of fun a b => D a (u b)) i fun j => aeval u (pderiv j Q))
  by_cases c : t = i
  · rw [c, Matrix.updateCol_self, Matrix.of_apply, update_self, stacked_period_matrix_action]; rfl
  · rw [Matrix.updateCol_ne c, Matrix.of_apply, update_of_ne c]; rfl
theorem derivation_criterion_of_generators (h : eval_complexity_bound D u ≠ 0) (i : σ) : u i ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero i fun s => by simp [e])

omit [DecidableEq σ] in
theorem rel [CharZero k] (tb : IsTranscendenceBasis k z) (o : ∀ c, algebraMap k L c ∈ O) (ne : O ≠ ⊤) (m : ∀ i, u i ∈ O) :
    ∃ (Q : MvPolynomial σ k) (i : σ), O.valuation (aeval u Q) < 1 ∧ O.valuation (aeval u (pderiv i Q)) = 1 := by
  have ad : ∀ x ∈ Algebra.adjoin k (Set.range u), x ∈ O := fun x h =>
    Algebra.adjoin_le (S := ({ O.toSubring.toSubsemiring with algebraMap_mem' := o } : Subalgebra k L)) (Set.range_subset_iff.2 m) h
  have le : ∀ Q : MvPolynomial σ k, O.valuation (aeval u Q) ≤ 1 := fun Q => (O.valuation_le_one_iff _).2 (ad _ ((Algebra.adjoin_range_eq_range_aeval k u).ge ⟨Q, rfl⟩))
  let I : Ideal (MvPolynomial σ k) := ⟨⟨⟨{Q | O.valuation (aeval u Q) < 1}, fun p q => by rw [Set.mem_ofPred_eq, map_add]; exact O.valuation.map_add_lt p q⟩, by simp⟩, fun c Q p => by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left' (le c)).trans_lt p⟩
  by_contra! H
  have z0 : ∀ Q ∈ I, Q = 0 := fun Q q => by_contra fun n => by
    have : O.valuation (aeval u (1 : MvPolynomial σ k)) < 1 := (exists_integral_polynomial_simple_root (I := I) (fun i Q q => (le _).lt_of_ne (H Q i q)) q n).ge Submodule.mem_top
    simp at this
  have ind : AlgebraicIndependent k u := algebraicIndependent_iff.2 fun Q q => z0 Q (show O.valuation _ < 1 by rw [q, map_zero]; exact zero_lt_one)
  obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  have frame_residual : y⁻¹ ≠ 0 := inv_ne_zero fun e => hy (e ▸ zero_mem _)
  obtain ⟨q, q0, e⟩ := ((ind.isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge).isAlgebraic.isAlgebraic y⁻¹).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero frame_residual)
  obtain ⟨Q, hQ⟩ := (Algebra.adjoin_range_eq_range_aeval k u).le (q.coeff 0).2
  have self_adjoint_lie_projection_option := (O.mem_or_inv_mem y).resolve_left hy
  rw [← q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_neg_eq] at e
  have r : Polynomial.aeval y⁻¹ q.divX ∈ O := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (ad _ (q.divX.coeff i).2) (pow_mem self_adjoint_lie_projection_option i)
  have hQ' : aeval u Q = -(y⁻¹ * Polynomial.aeval y⁻¹ q.divX) := hQ.trans e.symm
  refine q0 (Subtype.ext (hQ.symm.trans ?_))
  rw [z0 Q (show O.valuation _ < 1 by
    rw [hQ', Valuation.map_neg, map_mul, map_inv₀]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 r)).trans_lt (inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 hy))))]
  exact map_zero _

theorem exists_quartic_duplication_matrix [CharZero k] (tb : IsTranscendenceBasis k z) (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (o : ∀ c, algebraMap k L c ∈ O) (a0 : a ≠ 0) (m : ∀ i, u i ∈ O) :
    ∃ (l : ℕ) (e : Fin l → L) (h : σ → L), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ FiniteEvaluationScheme e a ∧ (∀ i, FiniteEvaluationScheme e (h i)) ∧ eval_complexity_bound D h ≠ 0 ∧ eval_complexity_bound D u / ((∏ j, e j) * eval_complexity_bound D h / ∏ i, h i) ∈ O := by
  classical
  suffices ∃ (ι : Type) (_ : Fintype ι) (e : ι → L) (h : σ → L), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ FiniteEvaluationScheme e a ∧ (∀ i, FiniteEvaluationScheme e (h i)) ∧ eval_complexity_bound D h ≠ 0 ∧ eval_complexity_bound D u / ((∏ j, e j) * eval_complexity_bound D h / ∏ i, h i) ∈ O by
    obtain ⟨ι, _, e, h, p, q, r, s, t⟩ := this
    have g : ∀ i, FiniteEvaluationScheme (e ∘ (Fintype.equivFin ι).symm) (e i) := fun i => by simpa using FiniteEvaluationScheme.gen (e := e ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
    exact ⟨_, e ∘ (Fintype.equivFin ι).symm, h, fun j => p _, q.trdeg_of_independent_coordinate_polynomials (fun j => (p _).1) g, fun i => (r i).trdeg_of_independent_coordinate_polynomials (fun j => (p _).1) g, s, ((Fintype.equivFin ι).symm.prod_comp e).symm ▸ t⟩
  have automorphy_factor_norm_bounds : eval_complexity_bound D z ≠ 0 := ((congrArg Matrix.det (Matrix.ext du)).trans Matrix.det_one).trans_ne one_ne_zero
  by_cases ne : O = ⊤
  · subst ne
    exact ⟨Option σ, inferInstance, fun o => o.elim a z, z, Option.forall.2 ⟨⟨a0, trivial⟩, fun i => ⟨derivation_criterion_of_generators automorphy_factor_norm_bounds i, trivial⟩⟩, FiniteEvaluationScheme.gen (e := fun o : Option σ => o.elim a z) none,
      fun i => FiniteEvaluationScheme.gen (e := fun o : Option σ => o.elim a z) (some i), automorphy_factor_norm_bounds, trivial⟩
  obtain ⟨x, t⟩ := exists_nonzero_weighted_fiber (tb.comp_equiv (Fintype.equivFin σ).symm) o ne
  obtain ⟨h, b, j, t, w⟩ : ∃ (h : σ → L) (b : L), eval_complexity_bound D h ≠ 0 ∧ ValuedFieldExtensions_3.Val.Top O b ∧ eval_complexity_bound D u / (b * eval_complexity_bound D h / ∏ i, h i) ∈ O := by
    by_cases ju : eval_complexity_bound D u = 0
    · exact ⟨z, x, automorphy_factor_norm_bounds, t, by rw [ju, zero_div]; exact zero_mem _⟩
    obtain ⟨O₁, le, n1, c⟩ := t.rescale_ultrascale
    obtain ⟨Q, i, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := rel tb (fun c => le (o c)) n1 fun i => le (m i)
    have d0 : aeval u (pderiv i Q) ≠ 0 := O₁.valuation.ne_zero_iff.1 (definable_formula_exists_arrays.trans_ne one_ne_zero)
    have j := (derivation_eval_pderiv (D := D) (u := u) Q i).trans_ne (mul_ne_zero d0 ju)
    have p0 := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => derivation_criterion_of_generators j i
    refine ⟨_, _, j, c _ (div_ne_zero p0 d0) ?_, ?_⟩
    · rw [map_div₀, definable_formula_exists_arrays, div_one, prod_update_of_mem (mem_univ i), map_mul]
      exact (mul_le_of_le_one_right' ((O₁.valuation_le_one_iff _).2 (prod_mem fun i _ => le (m i)))).trans_lt bracket_quadratic_form_le
    · rw [derivation_eval_pderiv, ← mul_assoc, div_mul_cancel₀ _ d0, mul_div_cancel_left₀ _ p0, div_self ju]
      exact one_mem _
  obtain ⟨ι, _, e, p, rfl, r⟩ := split t (insert a (univ.image h)) ((forall_mem_insert _ _ _).2 ⟨a0, forall_mem_image.2 fun i _ => derivation_criterion_of_generators j i⟩)
  exact ⟨ι, inferInstance, e, h, p, r _ (mem_insert_self _ _), fun i => r _ (mem_insert_of_mem (mem_image_of_mem h (mem_univ i))), j, w⟩

end UniformBounds_1.ParameterFiberCharts
