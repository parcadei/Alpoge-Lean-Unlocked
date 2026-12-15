import P.PolynomialSpecializationProperty_M84950

noncomputable section
open scoped Classical

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.bounded_polynomial_coordinate_presentation
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial w_arith.V.EffectiveForm_1

variable {ι : Type} [Fintype ι]

theorem pderiv_aeval_of_delta {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem aeval_aeval_int {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem variable_derivative_evaluation {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem aeval_pderiv_variable_add_const {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, variable_derivative_evaluation]

theorem sum_pderiv_variable {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [variable_derivative_evaluation, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem directional_deriv_add_const {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [aeval_pderiv_variable_add_const, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem polynomial_substitution_chain_rule {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = map_of_equiv_add_smul y (u ∘ coord) p := by
  have com_102 : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [aeval_aeval_int]; simp only [hy]
  simp only [pderiv_aeval_of_delta, map_sum, map_mul, com_102, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_of_equiv_add_smul, Function.comp_apply]

theorem degree_height_add_const {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ coefficient_height (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (coefficient_height_add_le _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, coefficient_height_monomial_le, coefficient_height_monomial_le]
    simp

theorem projective_condition_variable_1 {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : IntegralPolynomialModel.projective_point_field_condition N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show coefficient_height (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, coefficient_height_monomial_le]
  simp; omega

theorem exists_bounded_nested_representation {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : Bounded_1 c P) :
    IntegralPolynomialModel.projective_point_field_condition N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev uniform_polynomial_criterion := {l : ι // l ∉ Set.range e}

abbrev IndexedFunctionCompatibility := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev Variants_1 := uniform_polynomial_criterion e ⊕ Unit ⊕ IndexedFunctionCompatibility y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem add_shift_ne_zero (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem shift_nat_abs_le (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem card_coordinate_extension : Fintype.card ι = s + Fintype.card (uniform_polynomial_criterion e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (uniform_polynomial_criterion e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ Variants_1 e y ξ)

def exists_geometric_bound_of_generators (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem generator_index_image (a : Fin s) : exists_geometric_bound_of_generators e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [exists_geometric_bound_of_generators, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem generator_index_complement (l : uniform_polynomial_criterion e) : exists_geometric_bound_of_generators e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [exists_geometric_bound_of_generators, dif_neg l.2]

def value_1 : Variants_1 e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def exi_109 : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => value_1 e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (exists_geometric_bound_of_generators e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem aeval_substitution (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (exi_109 e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, generator_index_image, exi_109, shift, hy a]
  · have := generator_index_complement e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, exi_109, value_1]

omit [Fintype ι] [Fintype Φ] in
theorem aeval_aeval_1 (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (exi_109 e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [aeval_aeval_int]; simp only [aeval_substitution e y ξ E hy]

omit [Fintype Φ] in
theorem directional_derivative_subst (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (exi_109 e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        map_of_equiv_add_smul y (u ∘ exists_geometric_bound_of_generators e y ξ E) P :=
  polynomial_substitution_chain_rule _ _ _ _ (aeval_substitution e y ξ E hy) (fun _ _ => aeval_pderiv_variable_add_const _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def exists_local_hypersurface_presentation : Variants_1 e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem presentation_differential_left (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : uniform_polynomial_criterion e) :
    ∑ m, u m * aeval (exi_109 e y ξ E) (pderiv m (exists_local_hypersurface_presentation e y ξ E ρ (.inl l))) =
      map_of_equiv_add_smul y (u ∘ exists_geometric_bound_of_generators e y ξ E) (ρ l) :=
  directional_derivative_subst e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem presentation_differential_middle (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (exi_109 e y ξ E) (pderiv m (exists_local_hypersurface_presentation e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  directional_deriv_add_const _ _ _ _

omit [Fintype Φ] in
theorem presentation_differential_right (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : IndexedFunctionCompatibility y ξ) :
    ∑ m, u m * aeval (exi_109 e y ξ E) (pderiv m (exists_local_hypersurface_presentation e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - map_of_equiv_add_smul y (u ∘ exists_geometric_bound_of_generators e y ξ E) (ξ i) := by
  simp only [exists_local_hypersurface_presentation, map_sub, mul_sub, Finset.sum_sub_distrib, sum_pderiv_variable,
      directional_derivative_subst e y ξ E hy]

def polynomial_constraint_map (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (uniform_polynomial_criterion e → ℚ) where
  toFun v := (fun a => v (e a), fun l => map_of_equiv_add_smul y v (ρ l))
  map_add' v w := by
    ext <;> simp [map_of_equiv_add_smul, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [map_of_equiv_add_smul, Finset.mul_sum, mul_assoc]

theorem coordinate_map_injective_1 {ρ : ι → MvPolynomial ι ℤ} (hT : polynomial_coordinate_family_condition (Finset.univ.map e) ρ y) :
    Function.Injective (polynomial_constraint_map e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v wed_100
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst wed_100) a
    simpa [polynomial_constraint_map] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd wed_100) ⟨i, hi'⟩
    simp only [polynomial_constraint_map, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem coordinate_map_surjective {ρ : ι → MvPolynomial ι ℤ} (hT : polynomial_coordinate_family_condition (Finset.univ.map e) ρ y) :
    Function.Surjective (polynomial_constraint_map e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (coordinate_map_injective_1 e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_coordinate_extension e]

theorem exists_nonzero_relation_solution {ρ : ι → MvPolynomial ι ℤ} (hT : polynomial_coordinate_family_condition (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : uniform_polynomial_criterion e),
        map_of_equiv_add_smul y (v a) (ρ l) = 0 := by
  choose v wed_100 using fun a : Fin s => coordinate_map_surjective e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (wed_100 a)) b
    simpa [polynomial_constraint_map] using this
  · have := congrFun (congrArg Prod.snd (wed_100 a)) l
    simp only [polynomial_constraint_map, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem linear_independent_of_dual_derivations_1 {v : Fin s → ι → ℚ}
    (wed_100 : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [wed_100]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem valuation_estimate_of_polynomial_relations (hy : ∀ a, y (e a) ≠ 0) (hT : polynomial_coordinate_family_condition (Finset.univ.map e) ρ y) :
    aeval (exi_109 e y ξ E) (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian
        fun k => exists_local_hypersurface_presentation e y ξ E ρ (E k)) ≠ 0 := by
  rw [NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have height_bihomogeneous_le : ∀ q, ∑ m, u m * aeval (exi_109 e y ξ E) (pderiv m (exists_local_hypersurface_presentation e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have wed_100 : u ∘ exists_geometric_bound_of_generators e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [generator_index_image, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := height_bihomogeneous_le (.inl ⟨i, hi'⟩)
      rw [presentation_differential_left e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun wed_100 l
    simpa [generator_index_complement, u] using this
  · have := height_bihomogeneous_le (.inr (.inl t))
    rw [presentation_differential_middle] at this
    simpa [u] using this
  · have := height_bihomogeneous_le (.inr (.inr i))
    rw [presentation_differential_right e y ξ E ρ hy, wed_100] at this
    simpa [map_of_equiv_add_smul, u] using this

def extended_coordinate_assignment_2 (v : Fin s → ι → ℚ) (a : Fin s) : Variants_1 e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => map_of_equiv_add_smul y (v a) (ξ i)

def tangent_1 (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      extended_coordinate_assignment_2 e y ξ v a (E k)

omit [Fintype Φ] in
theorem tangent_comp_generator_embedding {v : Fin s → ι → ℚ} (wed_100 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    tangent_1 e y ξ E v a ∘ exists_geometric_bound_of_generators e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [tangent_1, generator_index_image, wed_100]
  · have h' : exists_geometric_bound_of_generators e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := generator_index_complement e y ξ E ⟨l, h⟩
    simp [tangent_1, h', extended_coordinate_assignment_2]

omit [Fintype Φ] in
theorem hypersurface_homogeneous_opposite (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (wed_100 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (h_lt_581 : ∀ a (l : uniform_polynomial_criterion e), map_of_equiv_add_smul y (v a) (ρ l) = 0) :
    NumberFieldPolynomials_7.dedekind_domain_field_condition_2.HomogeneousOppositeMap
        (fun k => exists_local_hypersurface_presentation e y ξ E ρ (E k)) (exi_109 e y ξ E) (tangent_1 e y ξ E v) := by
  refine ⟨fun a b => by simp [tangent_1], fun a k => ?_⟩
  have key : ∀ q, ∑ m, tangent_1 e y ξ E v a m * aeval (exi_109 e y ξ E)
      (pderiv m (exists_local_hypersurface_presentation e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [presentation_differential_left e y ξ E ρ hy, tangent_comp_generator_embedding e y ξ E wed_100]
      exact h_lt_581 a l
    · rw [presentation_differential_middle]
      simp [tangent_1, extended_coordinate_assignment_2]
    · rw [presentation_differential_right e y ξ E ρ hy, tangent_comp_generator_embedding e y ξ E wed_100]
      simp [tangent_1, extended_coordinate_assignment_2]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem subst_projective_coordinate_condition {N : ℕ} (hN : 2 ≤ N) (l : ι) : IntegralPolynomialModel.projective_point_field_condition N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := degree_height_add_const (exists_geometric_bound_of_generators e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := shift_nat_abs_le y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem hypersurface_projective_bound {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, IntegralPolynomialModel.projective_point_field_condition N b (ρ i))
    (hξ : ∀ i, Bounded_1 c (ξ i))
    (q : Variants_1 e y ξ) : IntegralPolynomialModel.projective_point_field_condition N (2 * (b + c) + 2) (exists_local_hypersurface_presentation e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (IntegralPolynomialModel.polynomial_growth_principle_1 ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (subst_projective_coordinate_condition e y ξ E hN)
    exact (IntegralPolynomialModel.polynomial_growth_principle_1 _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [exists_local_hypersurface_presentation]
    obtain ⟨h1, h2⟩ := degree_height_add_const (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (IntegralPolynomialModel.polynomial_growth_principle_1 ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (exists_bounded_nested_representation hN (hξ i))
      (subst_projective_coordinate_condition e y ξ E hN)
    have hn := (IntegralPolynomialModel.polynomial_growth_principle_1 _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (IntegralPolynomialModel.polynomial_growth_principle_1 _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (projective_condition_variable_1 hN _) hn
    simp only [exists_local_hypersurface_presentation]
    rw [sub_eq_add_neg]
    exact (IntegralPolynomialModel.polynomial_growth_principle_1 _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem hypersurface_aeval_generic_zero (hy : ∀ a, y (e a) ≠ 0) (hT : polynomial_coordinate_family_condition (Finset.univ.map e) ρ y)
    (q : Variants_1 e y ξ) :
    aeval (exi_109 e y ξ E) (exists_local_hypersurface_presentation e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [exists_local_hypersurface_presentation]
    rw [aeval_aeval_1 e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [exists_local_hypersurface_presentation, exi_109, value_1]
  · simp only [exists_local_hypersurface_presentation]
    rw [map_sub, aeval_aeval_1 e y ξ E hy]
    simp [exi_109, value_1]

omit [Fintype ι] [Fintype Φ] in
theorem normalized_point_ne_zero (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : exi_109 e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [exi_109, value_1] using add_shift_ne_zero y l
    · norm_num [exi_109, value_1]
    · simpa [exi_109, value_1] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem exists_bounded_coordinate_polynomial {c : ℕ} (hξ : ∀ i, Bounded_1 c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, Bounded_1 (c + 2) P ∧ exi_109 e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (IntegralPolynomialModel.polynomial_growth_principle_1 ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (projective_condition_variable_1 le_rfl _)
        (by omega),
      by simp [exi_109]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [exi_109, value_1]
      obtain ⟨h1, h2⟩ := degree_height_add_const (l : ι) (shift y l)
      have := shift_nat_abs_le y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [exi_109, value_1]⟩
      show coefficient_height (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, coefficient_height_monomial_le]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (IntegralPolynomialModel.polynomial_growth_principle_1 ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [exi_109, value_1]⟩

end System

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.bounded_polynomial_coordinate_presentation

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 CountingFieldsBounds_1.Tow_100.bounded_polynomial_coordinate_presentation

theorem polynomial_coefficient_condition_holds_1 : bounded_polynomial_coordinate_presentation := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, h_loc_20351, h_lt_581⟩ := exists_nonzero_relation_solution e y hT
  let E := (Fintype.equivFin (Variants_1 e y ξ)).symm
  refine ⟨v, Fintype.card (Variants_1 e y ξ), fun k => exists_local_hypersurface_presentation e y ξ E ρ (E k), exi_109 e y ξ E,
    tangent_1 e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), linear_independent_of_dual_derivations_1 e h_loc_20351,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨hypersurface_projective_bound e y ξ E ρ hN hρ hξ (E k), hypersurface_aeval_generic_zero e y ξ E ρ hy hT (E k)⟩,
    valuation_estimate_of_polynomial_relations e y ξ E ρ hy hT, normalized_point_ne_zero e y ξ E hy, hypersurface_homogeneous_opposite e y ξ E ρ hy h_loc_20351 h_lt_581,
    fun a => rfl, fun i => ⟨by simp [exi_109, value_1], fun a => by simp [tangent_1, extended_coordinate_assignment_2]⟩,
    exists_bounded_coordinate_polynomial e y ξ E hξ⟩
  have h1 := card_coordinate_extension e
  have h2 : Fintype.card (IndexedFunctionCompatibility y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [Variants_1, Fintype.card_sum, Fintype.card_unit]
  omega

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100

end
