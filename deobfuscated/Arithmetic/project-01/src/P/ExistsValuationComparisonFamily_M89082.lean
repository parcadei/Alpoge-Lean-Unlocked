import P.ExistsFiniteFiberOffExceptionalSet_M43545
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.D.extend_with_witnesses
open MvPolynomial Matrix SmoothHypersurfaces_1 ProjectiveVarieties_1.B
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {N q c d s : ℕ}

theorem exists_gl_of_dyadic_inverse [CharZero K] (O : ValuationSubring K) (t : (2 : K)⁻¹ ∈ O) {g : Matrix (Fin N) (Fin N) ℚ}
    (h : ∃ g', g * g' = 1 ∧ ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}) : ∃ u : GL (Fin N) O, ∀ i j, (u.val i j : K) = g i j := by
  obtain ⟨g', e, h⟩ := h
  have m : ∀ x ∈ Subring.closure {(2 : ℚ)⁻¹}, (x : K) ∈ O := (Subring.closure_le (t := O.toSubring.comap (Rat.castHom K))).2 (by
    rintro _ rfl
    simpa using t)
  have k : (Matrix.of fun i j => (⟨g i j, m _ (h i j).1⟩ : O)) * (Matrix.of fun i j => (⟨g' i j, m _ (h i j).2⟩ : O)) = 1 := Matrix.map_injective O.subtype_injective
    (((map_mul O.subtype.mapMatrix _ _).trans ((map_mul (Rat.castHom K).mapMatrix g g').symm.trans (by rw [e, map_one]))).trans (map_one O.subtype.mapMatrix).symm)
  exact ⟨⟨_, _, k, mul_eq_one_comm.1 k⟩, fun _ _ => rfl⟩
theorem adjoin_image_eq_top_of_base_change (v : GL (Fin q) A) (H : Fin q → is_polynomial_map N A) : gen (fun j => ∑ j', C (v.val j j') * H j') = gen H := by
  have l : ∀ (M : Matrix (Fin q) (Fin q) (is_polynomial_map N A)) H, gen (M *ᵥ H) ≤ gen H := fun M H => Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (gen H).sum_mem (t := Finset.univ) fun i _ => (gen H).mul_mem_left (M j i) (Ideal.subset_span (s := Set.range H) ⟨i, rfl⟩))
  refine (l (v.val.map C) H).antisymm (le_of_eq_of_le ?_ (l ((v⁻¹).val.map C) (v.val.map C *ᵥ H)))
  rw [mulVec_mulVec, ← Matrix.map_mul, v.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem aeval_preserves_congruence (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (f : A →+* B) (g : Matrix (Fin N) (Fin N) A) (v : Fin q → A) (G : Fin q → is_polynomial_map N A) :
    map f (∑ j, C (v j) * subst g (G j)) = ∑ j, C (f (v j)) * subst (g.map f) (map f (G j)) := by
  simp only [map_sum, map_mul, map_C, ((exists_subst_hom_preserving_constant N A _).2.2.2.2.2.1 B f).1]
theorem exists_map_of_cone_preserving (f : A →+* B) (x : bounded_family_indices N d → A) : map f (weighted_eval_linear x) = weighted_eval_linear fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
theorem eval_two_relation_of_algebraic_coefficients (x : bounded_family_indices N d → A) (β : Fin N →₀ ℕ) : (weighted_eval_linear x).coeff β = if h : β ∈ bounded_family_indices N d then x ⟨β, h⟩ else 0 := by
  rw [weighted_eval_linear, coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨β, h⟩ : bounded_family_indices N d) (fun α _ n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)]) (by simp), coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun α _ => by rw [coeff_monomial, if_neg fun e : α.1 = β => h (e ▸ α.2)]
theorem coefficient_bound_of_algebraic_independence {β : Fin N →₀ ℕ} : β ∈ bounded_family_indices N d ↔ β.degree = d := by simp [bounded_family_indices, Finsupp.degree_eq_sum]
theorem hom (x : bounded_family_indices N d → A) : (weighted_eval_linear x).IsHomogeneous d := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (coefficient_bound_of_algebraic_independence.1 α.2)
theorem exists_valuation_comparison_family {F : is_polynomial_map N A} (h : F.IsHomogeneous d) : weighted_eval_linear (fun α : bounded_family_indices N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun β => by
  rw [eval_two_relation_of_algebraic_coefficients]
  split_ifs with k
  exacts [rfl, (h.coeff_eq_zero (mt coefficient_bound_of_algebraic_independence.2 k)).symm]

def polynomial_of_parameters (z : (Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_family_indices N d → A) (j : Fin q) : is_polynomial_map N A :=
  ∑ j', C (z (.inl (.inr (j, j')))) * subst (Matrix.of fun k k' => z (.inl (.inl (k, k')))) (weighted_eval_linear fun α => z (.inr (j', α)))
attribute [local irreducible] bounded_family_indices weighted_eval_linear subst in
theorem exists_universal_polynomial_system (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (cont_diff_at_smul_fderiv_apply : polynomial_bounds_under_linear_change) (combine_algebra_blocks : polynomial_analytic_condition_1) (antilinear_part_eq : homogeneous_valuation_tests_nonempty) (N c d q : ℕ) (U : Fin q → is_polynomial_map N (MvPolynomial (Fin q × bounded_family_indices N d) ℚ)) (hU : ∀ j, U j = weighted_eval_linear fun α => X (j, α)) :
    ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × bounded_family_indices N d) ℚ) (a : Fin q × bounded_family_indices N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_family_indices N d) ℚ) (e : Fin N × Fin N ⊕ Fin q × Fin q → ℚ),
      ∀ (K : Type) [Field K] [CharZero K], (∀ G : Fin q → is_polynomial_map N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, exi_113 U y = G) ∧ ∀ y : _ → K, (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧
        (∀ O : ValuationSubring K, ((∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ↔ polynomial_family_valuation_bound_1 c O (exi_113 U y)) ∧ ∀ γ, (∀ j, exi_113 U (fun i => aeval (Sum.elim γ y) (a i)) j =
          ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (exi_113 U y j')) ∧ ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin q) O),
            (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) → polynomial_family_valuation_bound_1 c O (exi_113 U y) → polynomial_family_valuation_bound_1 c O (exi_113 U fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨E⟩ := antilinear_part_eq N c d (Fin q)
  obtain ⟨F, hF⟩ : ∃ F : Fin q → is_polynomial_map N (MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_family_indices N d) ℚ), ∀ j, F j = polynomial_of_parameters X j := ⟨_, fun _ => rfl⟩
  simp only [polynomial_of_parameters] at hF
  refine ⟨E.t, fun l => coefficient_eval U (E.φ l), fun i => (F i.1).coeff i.2.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0, fun K _ _ => ?_⟩
  have f : ∀ (y : _ → K) j, exi_113 U y j = weighted_eval_linear fun α => y (j, α) := fun y j => by
    rw [exi_113, eval_eq_zero_of_aeval_eq_zero_of_indep, hU, exists_map_of_cone_preserving]; exact congrArg weighted_eval_linear (funext fun α => aeval_X (R := ℚ) y (j, α))
  have m : ∀ (y : _ → K) γ j, exi_113 U (fun i : Fin q × bounded_family_indices N d => aeval (Sum.elim γ y) ((F i.1).coeff i.2.1)) j =
      ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (exi_113 U y j') := fun y γ j => by
    rw [f]
    refine (exists_map_of_cone_preserving (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun α : bounded_family_indices N d => (F j).coeff α.1).symm.trans ?_
    rw [exists_valuation_comparison_family (by rw [hF]; exact .sum _ _ _ fun j' _ => ((exists_subst_hom_preserving_constant N _ _).2.2.1 _ d (hom _)).C_mul _), hF, aeval_preserves_congruence exists_subst_hom_preserving_constant]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [f, exists_map_of_cone_preserving]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg weighted_eval_linear (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr (j', α)))]
  refine ⟨fun G h => ⟨fun i => (G i.1).coeff i.2.1, funext fun j => (f _ j).trans (exists_valuation_comparison_family (h j))⟩, fun y => ⟨funext fun i => ?_, fun O => ?_, fun γ => ⟨m y γ, ?_⟩⟩⟩
  · have k := congrArg (·.coeff i.2.1) (m y (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0) i.1)
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun k : Fin q × Fin q => if k.1 = k.2 then 1 else 0) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], Finset.sum_eq_single i.1 (fun j _ n => by simp [n.symm]) (by simp), (exists_subst_hom_preserving_constant N K _).1, f, f] at k
    simpa [eval_two_relation_of_algebraic_coefficients] using k
  · rw [E.good K O _ fun j => f y j ▸ hom _]
    refine and_congr ⟨fun h j α => ?_, fun h i => by simpa [f, eval_two_relation_of_algebraic_coefficients] using h i.1 i.2.1⟩ (exists_congr fun l => Eq.congr_left (congrArg O.valuation (RingHom.congr_fun
      (show (aeval y : _ →ₐ[ℚ] K).toRingHom.comp (coefficient_eval U) = coefficient_eval (exi_113 U y) from ringHom_ext (fun r => by simp) fun i => by simp [coefficient_eval, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]) (E.φ l))))
    rw [f, eval_two_relation_of_algebraic_coefficients]
    split_ifs
    exacts [h _, O.zero_mem]
  · rintro O u v hu wed_100 ⟨G, e, r⟩
    refine ⟨fun j => ∑ j', C (v.val j j') * subst u.val (G j'), funext fun j => ?_, (cont_diff_at_smul_fderiv_apply N c O _ _ G _ u ((adjoin_image_eq_top_of_base_change v _).trans ((combine_algebra_blocks N O ⊥ u).2.2.2.2.1 _ G))).1 r⟩
    rw [m, ← e, eval_eq_zero_of_aeval_eq_zero_of_indep, aeval_preserves_congruence exists_subst_hom_preserving_constant]
    exact Finset.sum_congr rfl fun j' _ => by rw [← wed_100, show (Matrix.of fun i i' => γ (.inl (i, i'))) = u.val.map O.subtype from Matrix.ext fun i i' => (hu i i').symm]; rfl

theorem exists_polynomial_of_unit_derivative (tb : arithmetic_valuation_hypothesis) (cont_diff_at_smul_fderiv_apply : polynomial_bounds_under_linear_change) (combine_algebra_blocks : polynomial_analytic_condition_1) (O : ValuationSubring K) {a : O} (u : IsUnit a) {F : matrix_coordinate_polynomial s N K} (h : ProjectiveVarieties_1.iterated_derivative_bound c d O F) : ProjectiveVarieties_1.iterated_derivative_bound c d O (C (a : K) * F) := by
  obtain ⟨F, rfl, r, I, k⟩ := h
  obtain ⟨⟨e, -, t⟩, -⟩ := tb s N d
  have p : ∀ β, exists_ratio_generators d (C a * F) β = C a * exists_ratio_generators d F β := fun β => MvPolynomial.ext _ _ fun α => by rw [t, coeff_C_mul, coeff_C_mul, t]
  refine ⟨C a * F, by rw [map_mul, map_C]; rfl, (cont_diff_at_smul_fderiv_apply N c O _ _ _ _ 1 (Eq.trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)) (combine_algebra_blocks N O _ 1).1.symm)).1 r, I, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact p β ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 (Ideal.subset_span ⟨β, p β⟩)
  · rw [show weighted_partial_coeff_matrix I (C a * F) = a • weighted_partial_coeff_matrix I F from Matrix.ext fun x y => by
      simp only [weighted_partial_coeff_matrix, of_apply, Matrix.smul_apply, pderiv_C_mul, mul_left_comm _ (C a), ← Finset.mul_sum, coeff_C_mul, smul_eq_mul], det_smul]
    exact (u.pow _).mul k

theorem matrix_coordinate_polynomial_of_nondegenerate (f : A →+* B) (x : relation_monomials s N d → A) : map f (sum_relation_monomials x) = sum_relation_monomials fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
def mat_105 (z : (Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ relation_monomials s N d → A) : matrix_coordinate_polynomial s N A :=
  C (z (.inl (.inr (0, 0)))) * matrix_action_on_polynomial (Matrix.of fun i j => z (.inl (.inl (i, j)))) (sum_relation_monomials fun α => z (.inr α))
attribute [local irreducible] relation_monomials sum_relation_monomials matrix_action_on_polynomial
theorem exists_rational_matrix_polynomials (ms : adjoint_quadratic_local_valuation_hypothesis) (tb : arithmetic_valuation_hypothesis) (cont_diff_at_smul_fderiv_apply : polynomial_bounds_under_linear_change) (combine_algebra_blocks : polynomial_analytic_condition_1) (admissible_polynomial_family_estimate : iterated_derivative_bound_matrix_action) (s N c d : ℕ) :
    ∃ (a : relation_monomials s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ relation_monomials s N d) ℚ) (e : Fin N × Fin N ⊕ Fin 1 × Fin 1 → ℚ), ∀ (K : Type) [Field K] [CharZero K] (y : relation_monomials s N d → K),
      (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧ ∀ γ, sum_relation_monomials (fun i => aeval (Sum.elim γ y) (a i)) = C (γ (.inr (0, 0))) * matrix_action_on_polynomial (Matrix.of fun i j => γ (.inl (i, j))) (sum_relation_monomials y) ∧
        ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin 1) O), (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) →
          ProjectiveVarieties_1.iterated_derivative_bound c d O (sum_relation_monomials y) → ProjectiveVarieties_1.iterated_derivative_bound c d O (sum_relation_monomials fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨F, hF⟩ : ∃ F : matrix_coordinate_polynomial s N (MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ relation_monomials s N d) ℚ), F = mat_105 X := ⟨_, rfl⟩
  rw [mat_105] at hF
  have mu : matrix_polynomial_degree_bound d F := fun α k => by
    rw [mem_support_iff, hF, coeff_C_mul] at k
    exact ((ms s N _ _).2.2.2.1 d ((ms s N _ 0).2.2.2.2.1 d _).1).1 _ (mem_support_iff.2 (right_ne_zero_of_mul k))
  refine ⟨fun i => F.coeff i.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1, fun K _ _ y => ?_⟩
  have m : ∀ γ, sum_relation_monomials (fun i : relation_monomials s N d => aeval (Sum.elim γ y) (F.coeff i.1)) = C (γ (.inr (0, 0))) * matrix_action_on_polynomial (Matrix.of fun i j => γ (.inl (i, j))) (sum_relation_monomials y) := fun γ => by
    refine (matrix_coordinate_polynomial_of_nondegenerate (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun i : relation_monomials s N d => F.coeff i.1).symm.trans ?_
    rw [((ms s N _ F).2.2.2.1 d mu).2.2.2, hF, map_mul, map_C, ((ms s N _ _).2.2.2.2.2.1 K _).1, matrix_coordinate_polynomial_of_nondegenerate]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg sum_relation_monomials (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr α))]
  refine ⟨funext fun i => ?_, fun γ => ⟨m γ, fun O u v hu wed_100 h => ?_⟩⟩
  · have k := congrArg (·.coeff i.1) (m (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1))
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun _ : Fin 1 × Fin 1 => 1) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], (ms s N K _).1] at k
    simpa [((ms s N K 0).2.2.2.2.1 d _).2] using k
  · rw [m, ← wed_100, show (Matrix.of fun i i' => γ (.inl (i, i'))) = (Matrix.GeneralLinearGroup.map O.subtype u).val from Matrix.ext fun i i' => (hu i i').symm]
    exact exists_polynomial_of_unit_derivative tb cont_diff_at_smul_fderiv_apply combine_algebra_blocks O (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit) (admissible_polynomial_family_estimate s N c d K O _ _ ((ms s N K 0).2.2.2.2.1 d y).1 (fun i j => ⟨(u.val i j).2, ((u⁻¹).val i j).2⟩) h)
end ProjectiveVarieties_1.D.extend_with_witnesses
