import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace IntermediateValuation_1

open Module IntermediateField

theorem finrank_span_le_of_generic_relations {k k' M M' : Type} [Field k] [Field k'] [Algebra k k'] [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] [Module k' M'] [IsScalarTower k k' M']
    {ε : M →ₗ[k] M'} (h : IsBaseChange k' ε) (N : Submodule k M) (N' : Submodule k' M')
    [FiniteDimensional k N] [FiniteDimensional k' N'] (hN : ∀ x ∈ N, ε x ∈ N') :
    finrank k N ≤ finrank k' N' := by
  classical
  let b := Module.finBasis k N
  let v : Fin (finrank k N) → M := fun i => (b i : M)
  have wed_100 : LinearIndependent k v := b.linearIndependent.map' N.subtype N.ker_subtype
  have hs : LinearIndepOn k id (Set.range v) := (linearIndepOn_id_range_iff wed_100.injective).2 wed_100
  let B := Basis.extend hs
  let B' := IsBaseChange.basis B h
  let j : Fin (finrank k N) → hs.extend (Set.subset_univ _) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c hac =>
    wed_100.injective (by have h' := congrArg Subtype.val hac; exact h')
  have hli : LinearIndependent k' (fun i => ε (v i)) := by
    have := B'.linearIndependent.comp j hj
    convert this using 1
    funext i
    simp [B', B, j, IsBaseChange.basis_apply, Basis.coe_extend]
  let w : Fin (finrank k N) → N' := fun i => ⟨ε (v i), hN _ (b i).2⟩
  have hw : LinearIndependent k' w := LinearIndependent.of_comp N'.subtype hli
  simpa using hw.fintype_card_le_finrank

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

theorem pow_mul_mem_of_span_mul_le (x y : K) (hy : y ∈ Algebra.adjoin k {x}) :
    algebraMap K K' y ∈ Algebra.adjoin k' {algebraMap K K' x} := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

def hom (x : K) : Algebra.adjoin k {x} →+* Algebra.adjoin k' {algebraMap K K' x} where
  toFun y := ⟨algebraMap K K' y, pow_mul_mem_of_span_mul_le x y.1 y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem finite_monomial_family_bound (x f : K) (x' : K') (hx : algebraMap K K' x = x')
    (hf : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k' {x'}) (algebraMap K K' f) := by
  subst hx
  refine IsIntegral.map_of_comp_eq (hom (k := k) (k' := k') x) (algebraMap K K') ?_ hf
  ext y
  rfl

theorem coordinate_pow_mem_of_homogeneous_system (φ : K) (m : ℕ) (f : K) (hf : f ∈ PolynomialLinearAlgebra_1.bounded_degree_values k φ m) :
    algebraMap K K' f ∈ PolynomialLinearAlgebra_1.bounded_degree_values k' (algebraMap K K' φ) m := by
  have : PolynomialLinearAlgebra_1.bounded_degree_values k φ m ≤
      ((PolynomialLinearAlgebra_1.bounded_degree_values k' (algebraMap K K' φ) m).restrictScalars k).comap
        (IsScalarTower.toAlgHom k K K').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h1, h2⟩
    refine Submodule.subset_span ⟨finite_monomial_family_bound φ y _ rfl h1, ?_⟩
    have := finite_monomial_family_bound (k := k) (k' := k') φ⁻¹ (y / φ ^ m) _ (map_inv₀ (algebraMap K K') φ) h2
    rwa [map_div₀, map_pow] at this
  exact this hf

theorem gram_form_eq_quadratic_of_sum (ω : Ω[K⁄k]) (hω : ω ∈ joint_arithmetic_bounds k K) :
    KaehlerDifferential.map k k' K K' ω ∈ joint_arithmetic_bounds k' K' := by
  simp only [joint_arithmetic_bounds, Submodule.mem_iInf] at hω ⊢
  intro W hW
  let O := W.comap (algebraMap K K')
  have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' K']
    exact hW _
  have hle : SmoothCurve_1.formsOn_1 k (O : Set K) ≤
      ((SmoothCurve_1.formsOn_1 k' (W : Set K')).restrictScalars k).comap
        ((KaehlerDifferential.map k k' K K').restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, u, hu, rfl⟩
    show KaehlerDifferential.map k k' K K' (c • KaehlerDifferential.D k K u) ∈
      SmoothCurve_1.formsOn_1 k' (W : Set K')
    rw [LinearMap.map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul K' c (KaehlerDifferential.D k' K' (algebraMap K K' u))]
    exact Submodule.subset_span ⟨_, hc, _, hu, rfl⟩
  exact hle (hω O hO)

end

end IntermediateValuation_1

theorem valuation_extension_property_18 : field_parameter_condition_3 := by
  intro _ _ hFG _ hEF k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj g hg
  obtain ⟨h_loc_12400, h_le_4701, exists_weighted_homogeneous_monic_relation⟩ := hEF k K k' K' hK halg hadj
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Algebra.IsPushout k k' K K' := h_loc_12400.symm
  have : FiniteDimensional k (joint_arithmetic_bounds k K) := ((hFG k K).2 hK).1
  have : FiniteDimensional k' (joint_arithmetic_bounds k' K') := ((hFG k' K').2 h_le_4701).1
  have hg' : rational_bivariate_degree_condition k' K' (Module.finrank k' (joint_arithmetic_bounds k' K')) :=
    ((hFG k' K').1 _).2 ⟨h_le_4701, rfl⟩
  have h_loc_8429 : Module.finrank k (joint_arithmetic_bounds k K) = g := (((hFG k K).1 g).1 hg).2
  have h1 : g ≤ Module.finrank k' (joint_arithmetic_bounds k' K') := h_loc_8429 ▸
    IntermediateValuation_1.finrank_span_le_of_generic_relations (KaehlerDifferential.isBaseChange k k' K K') _ _
      fun ω hω => IntermediateValuation_1.gram_form_eq_quadratic_of_sum ω hω
  obtain ⟨⟨φ, hφ⟩, szp_100⟩ := hg
  obtain ⟨trace_bound_of_entry_bounds, h_arg_11566, exi_115⟩ := szp_100 φ hφ
  obtain ⟨h_loc_1143, h_le_2070⟩ := exists_weighted_homogeneous_monic_relation φ trace_bound_of_entry_bounds
  have hφ' : algebraMap K K' φ ∉ (algebraMap k' K').range := by
    rintro ⟨c, hc⟩
    exact h_loc_1143 (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨_, _, h_loc_15145⟩ := hg'.2 _ hφ'
  set g' := Module.finrank k' (joint_arithmetic_bounds k' K')
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {φ}) K := Module.finrank_pos
  obtain ⟨m, hm, hm', exists_homogeneous_specialization⟩ :=
    (exi_115.and (h_loc_15145.and (Filter.eventually_ge_atTop (g + g' + 1)))).exists
  rw [h_le_2070] at hm'
  have hmn : m ≤ m * Module.finrank (IntermediateField.adjoin k {φ}) K :=
    Nat.le_mul_of_pos_right m hn
  have : FiniteDimensional k (PolynomialLinearAlgebra_1.bounded_degree_values k φ m) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k' (PolynomialLinearAlgebra_1.bounded_degree_values k' (algebraMap K K' φ) m) :=
    Module.finite_of_finrank_pos (by omega)
  have h2 := IntermediateValuation_1.finrank_span_le_of_generic_relations
    (Algebra.IsPushout.out (R := k) (S := k') (R' := K) (S' := K'))
    (PolynomialLinearAlgebra_1.bounded_degree_values k φ m) (PolynomialLinearAlgebra_1.bounded_degree_values k' (algebraMap K K' φ) m)
    fun f hf => IntermediateValuation_1.coordinate_pow_mem_of_homogeneous_system φ m f hf
  have : g' = g := by
    change _ ≤ Module.finrank k' (PolynomialLinearAlgebra_1.bounded_degree_values k' (algebraMap K K' φ) m) at h2
    omega
  exact this ▸ hg'

end w_arith.SmoothCurve_1
