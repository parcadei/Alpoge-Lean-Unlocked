import P.PeriodMatrixCompatibility_M53693
import P.SubstitutionReindex_M10951

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Equ_100} [NumberField M]
  {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n)} {θ' : auxiliary_index_type n' → Alg_100}
  {Φ' : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n' ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n')} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def rational_coordinate_projection (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] auxiliary_index_type n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def polynomial_vector_map : auxiliary_index_type n →ₗ[ℚ] V n := (AddMonoidHom.mk' chain_of_injective_reindexing reindex_add_1).toRatLinearMap

omit [Fintype n] in
theorem retract_smul_chain (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : auxiliary_index_type n) : rational_coordinate_projection l (t • chain_of_injective_reindexing a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [rational_coordinate_projection, chain_of_injective_reindexing, this]

omit [Fintype n] in
theorem ext_of_equal_matrix_coordinates {x y : V n} (h : ∀ l, rational_coordinate_projection l x = rational_coordinate_projection l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_basis_integral_repr : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (auxiliary_index_type n)),
    (∀ i, chain_of_injective_reindexing (b' i) = b i) ∧ ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [chain_of_injective_reindexing, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := IntegralPolynomials_4.mem_lattice_iff_int_pair.1 ha
    rcases i with i | i <;> simp

theorem coordinate_span_induction {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • chain_of_injective_reindexing a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_basis_integral_repr (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_compatible_linear_lift (φ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φ a)) ∧
    ∀ l x, rational_coordinate_projection l (φ' x) = φ (rational_coordinate_projection l x) := by
  obtain ⟨b, b', e, -⟩ := exists_basis_integral_repr (n := n)
  have k : ∀ a, b.constr ℝ (fun i => chain_of_injective_reindexing (φ (b' i))) (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => chain_of_injective_reindexing (φ (b' i))).restrictScalars ℚ).comp polynomial_vector_map)
    (f₂ := polynomial_vector_map.comp φ) fun i => by
      change b.constr ℝ _ (chain_of_injective_reindexing (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => coordinate_span_induction (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, retract_smul_chain, retract_smul_chain, map_smul]

end

structure PeriodComplexStructure_1 (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n) : Prop where
  p : ∀ a, P a = eve_101 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = rational_coordinate_projection l (J (chain_of_injective_reindexing a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem exists_period_complex_structure (h : Adj_101 Ω) : ∃ P J j, PeriodComplexStructure_1 Ω P J j := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := compatible_positive_complex_structure h
  rw [← hP] at derivation_coordinate_eq_sum
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [derivation_coordinate_eq_sum, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [derivation_coordinate_eq_sum, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => rational_coordinate_projection l ∘ₗ J'.restrictScalars ℚ ∘ₗ polynomial_vector_map, congrFun hP, derivation_coordinate_eq_sum,
    fun _ _ => rfl, fun a b => (deriv_eq_sub_base_value a b).2, tensor_valuation_bound⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → auxiliary_index_type n' →ₗ[ℚ] auxiliary_index_type n'}

theorem PeriodComplexStructure_1.polynomial_expression_bound_map_of_monomials (h : PeriodComplexStructure_1 Ω P J j) (h' : PeriodComplexStructure_1 Ω' P' J' j') {φ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n'} :
    period_matrix_compatibility Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := exists_compatible_linear_lift φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := coordinate_span_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := coordinate_span_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (ext_of_equal_matrix_coordinates fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end PlaneCurveParametrizationData
