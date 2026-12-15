import P.IterateGrowthBounds_M33989
import P.TendstoOfFlatValuationTransfer_M10670

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuedIntermediateField.W
open Set MvPolynomial UniformPoints_1.ValuationTheory_1

variable {k K ι σ : Type} [Field k] [Field K] [Algebra k K]

theorem algebraic_of_integral_adjoin {R : Type} [CommRing R] [IsDomain R] [Algebra R K] {S : Set K}
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k S) K)
    (hR : ∀ r, algebraMap R K r ∈ Algebra.adjoin k S) (h : ∀ x ∈ Algebra.adjoin k S, IsIntegral R x) :
    Algebra.IsAlgebraic R K := by
  let B := Algebra.adjoin k S
  let _ : Algebra R B := ((algebraMap R K).codRestrict B hR).toAlgebra
  have _ : IsScalarTower R B K := .of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsIntegral R B :=
    ⟨fun x => (isIntegral_algHom_iff (IsScalarTower.toAlgHom R B K) Subtype.val_injective).1 (h x.1 x.2)⟩
  have _ : Algebra.IsAlgebraic B K := IntermediateField.isAlgebraic_adjoin_iff_top.1 hK
  exact Algebra.IsIntegral.trans_isAlgebraic R B K

theorem exists_injective_polynomial_map [Finite ι] {z : σ → K} (tb : IsTranscendenceBasis k z) (ξ : ι → K)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k (range ξ)) K) : ∃ φ : MvPolynomial σ k →ₐ[k] K,
    Function.Injective φ ∧ (∀ r, φ r ∈ Algebra.adjoin k (range ξ)) ∧ ∀ x ∈ Algebra.adjoin k (range ξ), φ.toRingHom.IsIntegralElem x := by
  have _ : Algebra.FiniteType k (Algebra.adjoin k (range ξ)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range ξ, rfl⟩)
  obtain ⟨s, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (range ξ))
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin s) := by
    let _ : Algebra (MvPolynomial (Fin s) k) K := ((Subalgebra.val _).comp g).toRingHom.toAlgebra
    have _ : IsScalarTower k (MvPolynomial (Fin s) k) K := .of_algHom ((Subalgebra.val _).comp g)
    have _ : FaithfulSMul (MvPolynomial (Fin s) k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp inj)
    have _ : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) K := algebraic_of_integral_adjoin hK (fun r => (g r).2) fun x m => (int ⟨x, m⟩).map (Subalgebra.val _).toRingHom
    rw [← Cardinal.eq, tb.cardinalMk_eq_trdeg, ← trdeg_add_eq k (MvPolynomial (Fin s) k), trdeg_eq_zero (R := MvPolynomial (Fin s) k), add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
  exact ⟨(Subalgebra.val _).comp (g.comp (rename e)), Subtype.val_injective.comp (inj.comp (rename_injective e e.injective)), fun r => (g _).2, fun x m =>
    (RingHom.IsIntegral.trans (rename (R := k) e).toRingHom g.toRingHom (RingHom.isIntegral_of_surjective _ (renameEquiv k e).surjective) int ⟨x, m⟩).map (Subalgebra.val _).toRingHom⟩

theorem valuation_basis_condition [Finite σ] [DecidableEq σ] [Finite ι] {z : σ → K} (tb : IsTranscendenceBasis k z) (ξ : ι → K)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k (range ξ)) K) {a : K}
    (O : ValuationSubring K) (exists_invariant_of_bounded_degree : ∀ c, algebraMap k K c ∈ O) (hξ : ∀ l, ξ l ∈ O) (nonarchimedean_sum_le_one_mul : a ∉ O) :
    ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧ ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) ∧
      (∀ j ≠ i, u j ∈ range ξ) ∧ (∀ l, ξ l ∈ O) ∧ a ∉ O := by
  have sub : range ξ ⊆ range fun o : Option ι => o.elim (1 : K)⁻¹ ξ := range_subset_iff.2 fun l => ⟨some l, rfl⟩
  obtain ⟨φ, inj, hφ, int⟩ := exists_injective_polynomial_map tb ξ hK
  let _ : Algebra (MvPolynomial σ k) K := φ.toRingHom.toAlgebra
  have _ : FaithfulSMul (MvPolynomial σ k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have _ : Algebra.IsAlgebraic (MvPolynomial σ k) K := algebraic_of_integral_adjoin hK hφ int
  have le : Algebra.adjoin k (range ξ) ≤ { O.toSubring.toSubsemiring with algebraMap_mem' := exists_invariant_of_bounded_degree } := Algebra.adjoin_le (by
    rintro _ ⟨l, rfl⟩
    exact hξ l)
  obtain ⟨π, U, pp, generator_u_ne_zero, ModularLinearAlgebra, lt, un⟩ := coordinate_pow_mem_of_homogeneous_system (R := MvPolynomial σ k) fun i => nonarchimedean_sum_le_one_mul (pow_mul_mem_of_span_mul_le O (fun r => le (hφ r)) i)
  have is_admissible_matrix : ∀ x ∈ Algebra.adjoin k (range ξ), x ∈ U := fun x m => pow_mul_mem_of_span_mul_le U ModularLinearAlgebra (int x m)
  have xU : ∀ l, ξ l ∈ U := fun l => is_admissible_matrix _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  have matrix_relation_complexity_bound : (1 : K)⁻¹ ∈ U := by
    rw [inv_one]
    exact U.one_mem
  obtain ⟨i, hi⟩ : π.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun z => by
    have e := vars_eq_empty_iff_eq_C.1 z
    refine pp.not_isUnit ?_
    rw [e]
    exact (Ne.isUnit fun c => pp.ne_zero (e.trans ((congrArg C c).trans C_0))).map C
  obtain ⟨f, hf⟩ := swap (Δ := 1) U (fun c => is_admissible_matrix _ (Subalgebra.algebraMap_mem _ c)) ξ xU (Subalgebra.one_mem _) one_ne_zero matrix_relation_complexity_bound
      (fun j : {j // j ≠ i} => φ (X j.1)) (fun j => Algebra.adjoin_mono sub (hφ _)) fun P n => by
    have n' : rename (Subtype.val : {j // j ≠ i} → σ) P ≠ 0 := (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 n
    refine (congrArg _ ((aeval_rename Subtype.val (φ ∘ X) P).symm.trans (DFunLike.congr_fun (aeval_unique φ).symm _))).trans (un _ fun ⟨q, e⟩ => ?_)
    have m : i ∈ (rename (Subtype.val : {j // j ≠ i} → σ) P).vars := by
      rw [e] at n' ⊢
      rw [vars_def, Multiset.mem_toFinset] at hi ⊢
      rw [degrees_mul_eq pp.ne_zero (right_ne_zero_of_mul n')]
      exact Multiset.mem_add.2 (.inl hi)
    obtain ⟨j, -, q⟩ := mem_vars_rename _ _ m
    exact j.2 q
  obtain ⟨u, hu, e⟩ := exists_valuation_adapted_coordinates tb U i _ ((map_ne_zero_iff _ inj).2 pp.ne_zero) lt hf
  exact ⟨U, u, i, hu, fun j h => ⟨_, (e j h).symm⟩, xU, generator_u_ne_zero⟩

theorem height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6 := by
  intro k K _ _ _ _ _ σ _ _ z D f A hA a ha O exists_invariant_of_bounded_degree h_loc_7295
  by_contra nonarchimedean_sum_le_one_mul
  have valuation_algebra_map : range (fun b : A => (b : K)) = (A : Set K) := by
    ext x
    simp
  obtain ⟨U, u, i, hu, hj, xU, generator_u_ne_zero⟩ := valuation_basis_condition f.tb (fun b : A => (b : K)) (by rw [valuation_algebra_map]; exact hA) O exists_invariant_of_bounded_degree (fun b => h_loc_7295 b.1 b.2) nonarchimedean_sum_le_one_mul
  exact generator_u_ne_zero (ha U ⟨fun b hb => xU ⟨b, hb⟩, u, i, hu, fun j h => by
    obtain ⟨b, e⟩ := hj j h
    rw [← e]
    exact b.2⟩)

end UniformPoints_1.ValuedIntermediateField.W
