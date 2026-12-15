import P.PowMulMemOfSpanMulLe_M15561
import P.PadicComplexRealization_M04784
import P.OrderedFamilyIso_M92031
import P.SubstitutionReindex_M10951
import P.ReductionNeZeroOfEven_M89814

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : Equ_100}
  [NumberField M] {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n)}
  {θ' : auxiliary_index_type n' → Alg_100} {Φ' : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n' ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n')} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem reindex_nsmul (k : ℕ) (a : auxiliary_index_type n) : chain_of_injective_reindexing (k • a) = (k : ℝ) • chain_of_injective_reindexing a := by ext <;> simp [chain_of_injective_reindexing]

omit [DecidableEq n'] [Fintype n'] in
theorem exists_continuous_linear_extension (φ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => chain_of_injective_reindexing (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' chain_of_injective_reindexing reindex_add_1).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' chain_of_injective_reindexing reindex_add_1).toRatLinearMap.comp φ) fun i => by
      have : chain_of_injective_reindexing (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [chain_of_injective_reindexing, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (chain_of_injective_reindexing (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem valuation_bound_double_lattice (h : Adj_101 Ω) (l : (n → ℤ) × (n → ℤ)) : trdeg_of_independent_coordinate_polynomials 1 ((2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions Ω) = EvenAutomorphicFunctionConditions Ω := by
  have := h.lattice_action_eq_sign_smul ((2 : ℤ) • l)
  rw [AdjointGeneratingTriple.period_pair_smul_1, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem automorphic_norm_chain_bound (h : Adj_101 Ω) {u l : auxiliary_index_type n} (hu : 2 • u ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n) (hl : l ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n) :
    trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (2 • l)) (trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing u) (EvenAutomorphicFunctionConditions Ω)) = trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing u) (EvenAutomorphicFunctionConditions Ω) := by
  obtain ⟨z, hz⟩ := PolynomialSystems.auxiliary_substitution_mem hu hl
  obtain ⟨x, hx⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 hl
  have := period_uniformization_comp 1 (chain_of_injective_reindexing u) (chain_of_injective_reindexing (2 • l)) (EvenAutomorphicFunctionConditions Ω)
  rw [reindex_nsmul 2 l, hx, Nat.cast_ofNat, valuation_bound_double_lattice h] at this
  rw [period_uniformization_comp, reindex_nsmul 2 l, hx, Nat.cast_ofNat, this, add_comm, AdjointGeneratingTriple.sym_skew (chain_of_injective_reindexing u)]
  congr 1
  refine AdjointGeneratingTriple.ex_eq_of_sub_even z ?_
  rw [← hx, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_skew, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← substitution_reindex, reindex_nsmul, AdjointGeneratingTriple.sym_smul_left]
  push_cast
  ring

theorem differentiable_product_germ (h : OrderedFamilyIso Ω Ω' φ N) (h_mem_2487 : Adj_101 Ω) (h_loc_12475 : Adj_101 Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φ i a)) ∧ ∀ u : ι → auxiliary_index_type n', (∀ i, 2 • u i ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n') →
      DifferentiablePointGerm Ω 1 (fun a => ∏ i, trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (u i)) (EvenAutomorphicFunctionConditions Ω') (T i a)) ∧ ∀ l, trdeg_of_independent_coordinate_polynomials 1 (((2 * N : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l)
        (fun a => ∏ i, trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (u i)) (EvenAutomorphicFunctionConditions Ω') (T i a)) = fun a => ∏ i, trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (u i)) (EvenAutomorphicFunctionConditions Ω') (T i a) := by
  choose T hT using fun i => exists_continuous_linear_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => dense_range_reindexing.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, substitution_reindex]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨DifferentiablePointGerm.witt_filtration_finset_prod h_mem_2487 (l := fun _ => 1) (fun _ => h_loc_12475)
    (fun _ => h_loc_12475.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h_loc_12475 _) (fun i => (T i).toLinearMap) A (fun i x => dense_range_reindexing.induction_on
      (p := fun x => eve_101 Ω' (T i x) = A i *ᵥ eve_101 Ω x) x
      (isClosed_eq (by unfold eve_101 complex_of_rooted_direction_system; fun_prop) (by unfold eve_101 complex_of_rooted_direction_system; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (AdjointGeneratingTriple.is_rat_lattice_embedding l)
  have tez_100 := IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, hw⟩
  rw [trdeg_of_independent_coordinate_polynomials, ← s, ← hw, ← reindex_nsmul, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (automorphic_norm_chain_bound h_loc_12475 (hu i) (h.den i w tez_100)) _

noncomputable def algebraic_coordinate_kernel (E : ℚ → Alg_100) (θ : auxiliary_index_type n → Alg_100) (b a : auxiliary_index_type n) : Alg_100 := E (auxiliary_polynomial_substitution_1 b a) * θ (a + b)

omit [DecidableEq n] in
theorem reindexed_evaluation_eq_scaled (k : PadicComplexRealization e Ω c E θ) (b a : auxiliary_index_type n) :
    trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing b) (EvenAutomorphicFunctionConditions Ω) (chain_of_injective_reindexing a) = c * e (algebraic_coordinate_kernel E θ b a) := by
  rw [trdeg_of_independent_coordinate_polynomials, ← reindex_add_1, k.exists_rational_intertwiner_of_weight_vanishing, algebraic_coordinate_kernel, map_mul, k.ex, substitution_reindex, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem quadratic_slice_chain {m : ℕ} (b : FiniteRelationWitnesses n m) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]

theorem coordinate_slice_transform (k : PadicComplexRealization e Ω c E θ) (a : auxiliary_index_type n) (b : FiniteRelationWitnesses n 2) :
    ComplexArithmetic.K.exi_110 2 Ω (chain_of_injective_reindexing ((2 : ℚ)⁻¹ • a)) b = c * e (algebraic_coordinate_kernel E θ (exists_coordinate_slice_degree_lt_three b) a) := by
  rw [ComplexArithmetic.K.exi_110, ← reindex_nsmul, ← quadratic_slice_chain, reindexed_evaluation_eq_scaled k, two_nsmul, ← add_smul]
  norm_num

theorem exists_nonzero_quadratic_slice (k : PadicComplexRealization e Ω c E θ) (a : auxiliary_index_type n) : ∃ b : FiniteRelationWitnesses n 2, c * e (algebraic_coordinate_kernel E θ (exists_coordinate_slice_degree_lt_three b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.reduction_ne_zero_of_even even_two two_ne_zero _)).imp fun b h => coordinate_slice_transform k a b ▸ h

theorem OrderedFamilyIso.paired_frame_bound_of_det (h : OrderedFamilyIso Ω Ω' φ N) (h_mem_2487 : Adj_101 Ω) (k' : PadicComplexRealization e Ω' c' E θ') :
    ∃ (y : auxiliary_index_type n) (u : auxiliary_index_type n') (d : ℂ), (2 * N) • y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n ∧ 2 • u ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n' ∧
      ∀ a, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) = d * e (∑ b : FiniteRelationWitnesses n (2 * N),
        let x := (2 * N) • exists_coordinate_slice_degree_lt_three b
        E (x.1 ⬝ᵥ x.2 + auxiliary_polynomial_substitution_1 x a + auxiliary_polynomial_substitution_1 y (a + x)) *
          ∏ i, E (auxiliary_polynomial_substitution_1 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := differentiable_product_germ h h_mem_2487 k'.sg
  obtain ⟨β, hβ⟩ := exists_nonzero_quadratic_slice k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => exists_coordinate_slice_degree_lt_three β) fun i => PolynomialSystems.smul_coordinate_mem two_ne_zero _
  have v : ∀ a, ∏ i, trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three β)) (EvenAutomorphicFunctionConditions Ω') (T i (chain_of_injective_reindexing a)) =
      c' ^ Fintype.card ι * e (∏ i, algebraic_coordinate_kernel E θ' (exists_coordinate_slice_degree_lt_three β) (φ i a)) := fun a => by
    simp only [t1, reindexed_evaluation_eq_scaled k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three β)) (EvenAutomorphicFunctionConditions Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (chain_of_injective_reindexing a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using AdjointGeneratingTriple.exists_smul_translate_of_periodic h_mem_2487 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (AdjointGeneratingTriple.sum_relation_operators (m := 2 * N) (F := F)) (chain_of_injective_reindexing 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-exists_coordinate_slice_degree_lt_three b, exists_coordinate_slice_degree_lt_three β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (PolynomialSystems.smul_coordinate_mem N2 b), PolynomialSystems.smul_coordinate_mem two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (chain_of_injective_reindexing (a - exists_coordinate_slice_degree_lt_three b))
  rw [Pi.smul_apply, trdeg_of_independent_coordinate_polynomials, ← quadratic_slice_chain, ← reindex_add_1, sub_add_cancel, substitution_reindex, smul_eq_mul, AdjointGeneratingTriple.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up x) = chain_of_injective_reindexing ((2 * N) • exists_coordinate_slice_degree_lt_three x) := by
    rw [reindex_nsmul, quadratic_slice_chain, AdjointGeneratingTriple.integral_generator_mod_prime, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((AdjointGeneratingTriple.up x).1 ⬝ᵥ (AdjointGeneratingTriple.up x).2 : ℤ) : ℂ) =
      (((2 * N) • exists_coordinate_slice_degree_lt_three x).1 ⬝ᵥ ((2 * N) • exists_coordinate_slice_degree_lt_three x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • exists_coordinate_slice_degree_lt_three x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [AdjointGeneratingTriple.up, dotProduct]
  simp only [Pi.smul_apply, AdjointGeneratingTriple.S, trdeg_of_independent_coordinate_polynomials, smul_eq_mul, e₁, e₂, ← quadratic_slice_chain, ← reindex_add_1, substitution_reindex, v]
  generalize (2 * N) • exists_coordinate_slice_degree_lt_three x = w, exists_coordinate_slice_degree_lt_three b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← AdjointGeneratingTriple.determinant_product_equations_add]
  congr 2
  simp only [auxiliary_polynomial_substitution_1, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end PlaneCurveParametrizationData
