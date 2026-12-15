import P.EventuallyReduceMulSpanPow_M45559
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.B.ArithmeticPlaces
open MvPolynomial IntermediateField Module ValuedFieldExtensions_6 E291425 AlgebraicCoordinates_1 ValuedPolynomial_5.ContainsSpecialLinear_1 w_arith.V.EffectiveForm_1 Height NumberField Sum w_arith w_arith.V w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev BinaryPolynomial_1 (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def coordinate_lift_mul_vec (x : σ → K) (p : BinaryPolynomial_1 σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def algebraic_dependence_over_tower (x : σ → K) (l : σ) (p : BinaryPolynomial_1 σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → BinaryPolynomial_1 (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => algebraic_dependence_over_tower x (inl s) (I t)
def DifferentialGeneratingSystem (l : σ) (p : BinaryPolynomial_1 σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem DifferentialGeneratingSystem.algebraic_dependence_over_tower {l : σ} {p} (h : DifferentialGeneratingSystem l p) (x : σ → K) : algebraic_dependence_over_tower x l p = 0 := by simp [ArithmeticPlaces.algebraic_dependence_over_tower, h.1, h.2]
theorem exists_common_exceptional_integer (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem exists_valuation_adapted_coordinates (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : BinaryPolynomial_1 σ, (Bounded_1 2 p.1 ∧ Bounded_1 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → DifferentialGeneratingSystem l' p) ∧ O.valuation (coordinate_lift_mul_vec x p) = 1 ∧ 1 ≤ O.valuation (algebraic_dependence_over_tower x l p) * sup_coordinate_valuation O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := exists_unit_valuation_chart O h0 (m := sup_coordinate_valuation O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := bounded_mv_polynomial_mono (variable_degree_and_coeff_sum_le l) one_le_two
  have d := bounded_add_succ evr_100 (variable_degree_and_coeff_sum_le l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, evr_100⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [coordinate_lift_mul_vec] using a, by simpa [algebraic_dependence_over_tower] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, evr_100⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [coordinate_lift_mul_vec] using a, by simpa [algebraic_dependence_over_tower] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [coordinate_lift_mul_vec, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [algebraic_dependence_over_tower, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem derivation_eval_quotient {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : BinaryPolynomial_1 σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (coordinate_lift_mul_vec x p) / coordinate_lift_mul_vec x p = algebraic_dependence_over_tower x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [arithmetic_valuation_hypothesis_3.value_direct_sum_ge_log_card, h]
  rw [coordinate_lift_mul_vec, algebraic_dependence_over_tower, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem exi_200 (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem intertwining_operator_comparison (B : ℕ) : recursive_complexity_bound B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + number_field_real_constant_1 F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have analytic_at_of_local_condition : 0 ≤ number_field_real_constant_1 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : log_discriminant F ≤ number_field_real_constant_1 F := div_le_self analytic_at_of_local_condition d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [recursive_complexity_bound, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (finite_type_of_open_fiber_point : FieldPointFunctor.polynomial_log_height_bound E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → BinaryPolynomial_1 ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, Bounded_1 G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, Bounded_1 G (p k).1 ∧ Bounded_1 G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ Exceptional_1 (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → DifferentialGeneratingSystem l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    pointwise_sum_mem (fun v => Real.log (isi_100 v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => coordinate_lift_mul_vec x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * recursive_complexity_bound (E G) F := by
  choose Q q0 bracket_quadratic_form_le definable_formula_exists_arrays using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have contract_wedge : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have eval_product_coeff_relation : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, Bounded_1 G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => bounded_mv_polynomial_rename (q0 i) _, fun i => by rw [aeval_rename, eval_product_coeff_relation, bracket_quadratic_form_le], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (contract_wedge i) none _, aeval_rename, eval_product_coeff_relation]
      exact definable_formula_exists_arrays i, fun i j h => exists_common_exceptional_integer _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => exists_common_exceptional_integer _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * coordinate_lift_mul_vec x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ DifferentialGeneratingSystem (inr j) (p k)) → v' s k / coordinate_lift_mul_vec x (p k) = algebraic_dependence_over_tower x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, coordinate_lift_mul_vec, algebraic_dependence_over_tower]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have blo_104 : ∀ γ, coordinate_minor (fun k => coordinate_lift_mul_vec x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).algebraic_dependence_over_tower x
    rw [exi_200 (lam x (p ∘ I γ)) (.of fun s t => algebraic_dependence_over_tower x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => algebraic_dependence_over_tower x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact exi_200 _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, mul_pow_add_sq_le])
  rw [← _root_.funext blo_104]
  exact (finite_type_of_open_fiber_point G _ ι κ ρ _ _ c (fun i => bounded_mv_polynomial_mono (tendsto_inv_pow_at_top_zero i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, add_le_mul_add_div i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [add_le_mul_add_div i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => blo_104 _ ▸ nz _) fun _ => blo_104 _ ▸ nz _

theorem antilinear_part_eq (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ FieldPointFunctor.polynomial_log_height_bound E := by
  refine ⟨_, ?_, exists_factor_cyclic_quotient⟩
  refine flat_local_transfer_1 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.measure_singleton_eq_zero (j := 0) le_rfl).add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters).add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.exists_exponential_counting_parameters Le.exists_exponential_counting_parameters
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.exists_exponential_counting_parameters (Le.pow Le.exists_exponential_counting_parameters (Le.pow Le.exists_exponential_counting_parameters c))).add Le.exists_exponential_counting_parameters
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (congruent_up_to_unit_transfer : number_field_valuation_condition_129) (cd : finite_valuation_condition_4) (sum_vanishes_iff_on_uniqueness_sets : local_conjugate_compatibility_prod) (ms : complex_tuple_condition_1) : differential_span_height_comparison := by
  intro F ι _ _ _ n ν k g r c S y M κ H group_preserves_bilinear_form weierstrass_invariants_and_torsion_mem polynomial_family_relation_of_det_bound H0 h_arg_4027 ne hH D U hD hU g₀ a f h h' symmetric_shear_conjugation q0 ta aeval_mem_span_of_quotient_span loc
  classical
  obtain ⟨-, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := sum_vanishes_iff_on_uniqueness_sets M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.pro_100.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (card_self_prod_le g)
  have continuous_polynomial_of_lie_reduction : g + 2 + (g + 2) ≤ T 7 g := flat_local_transfer_1 1 1 ((Le.measure_singleton_eq_zero (by omega)).add (Le.measure_singleton_eq_zero (by omega)))
  have mem : ∀ {x}, Quo_100 (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.quotient_mem_of_not_exceptional _ (quotient_size_monotone h (transform_mono (by omega) le_rfl))
  have tez_100 : ∀ l, Quo_100 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using coordinate_field_aeval (variable_degree_and_coeff_sum_le l) id
  have ope_100 : ∀ l, GermExpressionBound M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := map_aeval_eq_zero_of_ker_le (mem (quotient_size_monotone (tez_100 l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have product_mem_shifted_level := GermExpressionBound.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact ope_100 (e l)
  have exists_minor_with_bounded_coordinates_1 : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have coordinate_field_condition_var : ∀ {G P}, Bounded_1 G P → Quo_100 G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact coordinate_field_aeval b e
  obtain ⟨_, cartier_operator_of_perfect_field⟩ := exists_fintype_card_le (S := {p : BinaryPolynomial_1 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded_1 (g + 2) p.1 ∧ Bounded_1 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (encard_bounded_polynomial_pairs_le cd))
  generalize hQ : {p : BinaryPolynomial_1 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded_1 (g + 2) p.1 ∧ Bounded_1 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have exists_uniform_adjoint_residual_bound := fun {P} (b : Bounded_1 (g + 2) P) n => (product_mem_shifted_level P).exi_104 n (mem (computable_inv (quotient_size_monotone (coordinate_field_condition_var b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → DifferentialGeneratingSystem l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have twisted_power_sum_condition : ∀ I : B, Quo_100 (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => quotient_size_monotone (coordinate_field_of_matrix (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, algebraic_dependence_over_tower, sub_eq_add_neg]
      exact quotient_size_monotone (computable_pointwise_add_3 (normalized_inverse_mul (coordinate_field_condition_var (exists_strict_derivative_rank_one_update p _)) (computable_inv (coordinate_field_condition_var p))) (computable_neg_1 (normalized_inverse_mul (coordinate_field_condition_var (exists_strict_derivative_rank_one_update q _)) (computable_inv (coordinate_field_condition_var q))))) (by omega))
    (flat_local_transfer_1 5 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 cS)).norm_group_error_le.mul ((((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 cS)).mul (Le.mul Le.exists_exponential_counting_parameters ((Le.measure_singleton_eq_zero (j := 0) (le_iterate 0 g)).add Le.exists_exponential_counting_parameters))).add Le.exists_exponential_counting_parameters))))
  have sj : ∀ I : B, GermExpressionBound M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => GermExpressionBound.det fun s t =>
    ((product_mem_shifted_level _).mul (exists_uniform_adjoint_residual_bound (mQ _).1.1 (mQ _).2.1).2).fg_adjoin_and_is_transcendence_basis ((product_mem_shifted_level _).mul (exists_uniform_adjoint_residual_bound (mQ _).1.2 (mQ _).2.2).2)
  have shifted_commutator_sandwich_eq_zero : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := hom_200 (le_trans (by omega) g2)
  obtain ⟨E, hE, finite_type_of_open_fiber_point⟩ := antilinear_part_eq g
  have fs := spec finite_type_of_open_fiber_point (G := T 12 g) x ((↑) : Q → _) (flat_local_transfer_1 2 10 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 10 cs)).add (((Le.measure_singleton_eq_zero shifted_commutator_sandwich_eq_zero).mul (Le.measure_singleton_eq_zero shifted_commutator_sandwich_eq_zero)).hei_100 cartier_operator_of_perfect_field)))
    (fun i => (congruent_up_to_unit_transfer F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      bounded_mv_polynomial_mono (bounded_mv_polynomial_rename p1 _) (exists_alg_hom_of_relations 30 group_preserves_bilinear_form), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, GermExpressionBound.exists_bounded_local_ideal_expansion (z := M.z) (by
        rw [← p.2.2]; refine GermExpressionBound.ev ?_ P; rintro (_ | t); exacts [ope_100 (inl i), ope_100 (inl t)])⟩)).imp fun _ h => ⟨bounded_mv_polynomial_mono h.1 (flat_local_transfer_1 3 0
          ((Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 group_preserves_bilinear_form))).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 group_preserves_bilinear_form)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨bounded_mv_polynomial_mono (mQ p).1.1 (box_integer_coordinates (le_trans (by omega) g2)), bounded_mv_polynomial_mono (mQ p).1.2 (box_integer_coordinates (le_trans (by omega) g2))⟩)
    (fun p => ⟨(exists_uniform_adjoint_residual_bound (mQ p).1.1 (mQ p).2.1).1, (exists_uniform_adjoint_residual_bound (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, bounded_mv_polynomial_mono p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).exi_104 I.2.2 (mem (computable_inv (twisted_power_sum_condition I)))).1
  choose h₁ f1 f2 using aeval_mem_span_of_quotient_span
  obtain ⟨ι₁, _, a', a1, a2, a3, le_one_sub_inv_mul⟩ := matrix_submodule_bound_combined _ _ _ n ta
  obtain ⟨ι₂, _, b', evr_100, -, def_100, par_102⟩ := t2 _ _ _ _ _ _ (integral_base_of_positive_level _ _ _ _ f2) (matrix_submodule_bound_combined _ _ _ (2 * r) (integral_base_of_positive_level S 1 (fun t O => sup_coordinate_valuation O ![1, M.ξ t]) (fun t => lie_hom_of_commutator ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨GermExpressionBound.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨bracket_quadratic_form_le, one_mem _⟩, tez_100 (inl t), mem (quotient_size_monotone (tez_100 (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg lie_hom_of_commutator v⟩))
  have h_loc_7631 : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have continuity_condition_9 : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := flat_local_transfer_1 3 0 (((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 ((Fintype.card_fin n).trans_le polynomial_family_relation_of_det_bound))).mul (Le.measure_singleton_eq_zero (le_iterate 0 g))).add
    ((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (j := 0) (exists_alg_hom_of_relations 0 weierstrass_invariants_and_torsion_mem))).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have h_ne_zero_678 : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) continuity_condition_9
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => coordinate_lift_mul_vec X (I.1 s))
    (finrank ℚ F * (H + recursive_complexity_bound (E (T 12 g)) F))
    ⟨M.pro_100.1, exists_alg_hom_of_relations 7 (M.pro_100.2.1.trans group_preserves_bilinear_form), fun l => (M.pro_100.2.2 l).imp fun _ h => ⟨h.1, bounded_mv_polynomial_mono h.2.1 (exists_alg_hom_of_relations 7 group_preserves_bilinear_form), h.2.2⟩⟩ (exists_alg_hom_of_relations 7 weierstrass_invariants_and_torsion_mem)
    (fun _ h => M.quotient_mem_of_not_exceptional _ (quotient_size_monotone h (hom_200 le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (map_aeval_eq_zero_of_ker_le M.z.A.zero_mem).exists_bounded_local_ideal_expansion)) (pow_ne_zero _ symmetric_shear_conjugation) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [quotient_size_monotone (computable_pow_of_computable_exponent q0 n) h_ne_zero_678, quotient_size_monotone (a1 i).1 h_ne_zero_678, quotient_size_monotone (evr_100 i).1 continuity_condition_9])
    (fun I => ⟨I.2.2, twisted_power_sum_condition I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), quotient_size_monotone (normalized_inverse_mul (coordinate_field_condition_var (mQ _).1.1) (computable_inv (coordinate_field_condition_var (mQ _).1.2))) continuous_polynomial_of_lie_reduction⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have analytic_at_of_local_condition : 0 ≤ number_field_real_constant_1 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (flat_local_transfer_1 6 58
      (((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 58 weierstrass_invariants_and_torsion_mem)).mul ((((Le.measure_singleton_eq_zero (box_integer_coordinates hE)).mul (Le.measure_singleton_eq_zero (j := 0) (box_integer_coordinates hE)).norm_group_error_le).mul Le.exists_exponential_counting_parameters))).add (Le.measure_singleton_eq_zero (hom_200 le_rfl))))
    have exists_square_decomposition_of_quartic := mul_le_mul_of_nonneg_left (intertwining_operator_comparison (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have exi_119 := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have exists_affine_fourth_power_repr := (Finset.sum_le_card_nsmul .univ (fun t : S => lie_hom_of_commutator ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (h_loc_7631.trans (Nat.le_self_pow two_ne_zero _)))
    have count_le_succ_height_mul_pi := mul_le_mul_of_nonneg_left exists_affine_fourth_power_repr (Nat.cast_nonneg r)
    have height_succ_le_pow_two := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) analytic_at_of_local_condition)
    have base_le_threshold := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 analytic_at_of_local_condition)
    rw [(div_eq_iff (by linarith)).1 le_one_sub_inv_mul, (div_eq_iff (by linarith)).1 par_102, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at exi_119 count_le_succ_height_mul_pi height_succ_le_pow_two m
    linarith
  · choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using loc O o
    choose p q p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds using fun t : S => exists_valuation_adapted_coordinates O X (inl (inl t)) ((exists_minor_with_bounded_coordinates_1 t).trans_ne (M.pro_100.1.ne_zero (inl t))) fun z =>
      M.pro_100.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← exists_minor_with_bounded_coordinates_1, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have h_loc_23634 : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have closed_pair_orbit_bound := fun i b => (transpose_mul_form_eq_form_mul i b).symm.trans_ne (mul_ne_zero (projection_eq_of_bracket_eq_zero i b) (O.valuation.ne_zero_iff.1 ((mem_subfield_of_algebraic_sequence i b).trans_ne one_ne_zero)))
    have mul_vec_mem := fun i b => (mul_inv_eq_iff_eq_mul₀ (projection_eq_of_bracket_eq_zero i b)).2 ((transpose_mul_form_eq_form_mul i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨bounded_mv_polynomial_mono (c1 t).1 le_add_self, bounded_mv_polynomial_mono (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨bounded_mv_polynomial_mono (bounded_mv_polynomial_rename (p1 _ _) _) le_self_add, bounded_mv_polynomial_mono (bounded_mv_polynomial_rename (p2 _ _) _) le_self_add⟩,
        (h_loc_23634 _ _).trans_ne (closed_pair_orbit_bound _ _), (h_loc_23634 _ _).trans_ne (projection_eq_of_bracket_eq_zero _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, algebraic_dependence_over_tower X (inl (inl t)) (w t)) * ∏ i, (eval_coordinate_pair (D i) (u i)).1 := by
      have e0 : ∀ i, (eval_coordinate_pair (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine exi_200 _ _ _ (fun q t => (curve_point_vanishing_of_fiber_hypotheses t (inl (inr q)) (by simp)).algebraic_dependence_over_tower X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (curve_point_vanishing_of_fiber_hypotheses t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).algebraic_dependence_over_tower X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change algebraic_dependence_over_tower X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, h_arg_4027 l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have hlo_145 : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (arithmetic_valuation_hypothesis_3.map_aeval_of_commutes (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (derivation_eval_quotient (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => closed_pair_orbit_bound i b' ((hlo_145 _).symm.trans (congrArg Subtype.val z))) fun z => projection_eq_of_bracket_eq_zero i b' ((hlo_145 _).symm.trans (congrArg Subtype.val z)))
        rw [show coordinate_lift_mul_vec W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (hlo_145 _) (hlo_145 _)).trans (mul_vec_mem i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change algebraic_dependence_over_tower X (ε i (inr b)) _ = _
        simp only [algebraic_dependence_over_tower, pderiv_rename j, h_loc_23634, ← hlo_145]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, algebraic_dependence_over_tower, exists_common_exceptional_integer (ε i') (p i' b') o, exists_common_exceptional_integer (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, curve_point_vanishing_of_fiber_hypotheses, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using curve_point_bound_of_auxiliary_bounds t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact integer_ring_criterion_of_saturation t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [h_loc_23634, h_loc_23634, mul_vec_mem, mem_subfield_of_algebraic_sequence]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => triple_sub_one_mul_eq_zero i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => curve_point_bound_of_auxiliary_bounds l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, def_100, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [exists_minor_with_bounded_coordinates_1] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (coordinate_lift_mul_vec X (I.1 s))) = fun I s => coordinate_lift_mul_vec x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((product_mem_shifted_level _).mul (exists_uniform_adjoint_residual_bound (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((exists_alg_hom_of_relations 12 cs).trans (Nat.le_succ _)))

end
end ArithmeticPolynomials_5.B.ArithmeticPlaces
