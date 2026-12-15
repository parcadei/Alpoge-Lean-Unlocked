import P.DerivationTransferOfUnitJacobian_M12394
import P.ExistsAdditiveBaseChange_M12365
import P.ExistsEquivariantFrameLift_M14847
import P.ConjugateRelationIffSubMemLattice_M06991
import P.ExistsIterateStablePrimeSubset_M85684
import P.ExistsBihomogeneousCoordinates_M23913
import P.ExistsLatticeReprOfMem_M83603

namespace NumberFieldEmbeddings_1

open MvPolynomial Matrix ComplexArithmetic.K is_dependent_over_set

open Eff_100 in
def exists_abelian_uniformization_with_period_lattice : Prop := ∀ g, ∃ (K : Equ_100) (_ : NumberField K) (X : Abe_100 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dim X) → _) (u : _ →+ WittCoordinateLift X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ AbelianUniformizationCondition (U := U) t u ∧ Adj_101 Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : int_106.Alg_100 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem exists_finite_conjugacy_control (h : Gal_100 e Λ f) : ∃ s : Finset int_106.Alg_100, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, conjugate_coordinate_relation f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι int_106.Alg_100)
    {p : MvPolynomial ι int_106.Alg_100 | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => DualLieFrames.T.ProjectiveLatticeEmbedding.ofl_100 ⟨h.diff, h.ne, h.inj, h.scalar_eq_zero_of_tangent_relation, h.exists_finite_valuation_cover_2, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _ _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem equivariant_triple_product (h : Gal_100 e Λ f) :
    Gal_100 e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j, f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.exists_finite_valuation_cover_2
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.scalar_eq_zero_of_tangent_relation (T z) (T t) c ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem exists_abelian_uniformization_1 (h : Gal_100 e Λ f) :
    ∃ (K : int_106.Equ_100) (_ : NumberField K) (A : int_106.Abe_100 K) (c u : _), AbelianUniformization e A c Λ f u := by
  obtain ⟨s, hs⟩ := exists_finite_conjugacy_control (equivariant_triple_product h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set int_106.Alg_100)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.exists_equivariant_frame_lift _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', conjugate_coordinate_relation f σ z w ∧ conjugate_coordinate_relation f σ z' w' ∧ conjugate_coordinate_relation f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (prod_proportional_iff (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine exists_quotient_map_of_galois_orbit h (Q := conjugate_coordinate_relation f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [con_102 h k, add_sub_add_comm]
  exact add_mem ((con_102 h a').1 a) ((con_102 h b').1 b)

theorem exists_preimage_of_algebraic_1 (e : int_106.Alg_100 →+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ int_106.Alg_100 ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact minpoly.mem_range_of_degree_eq_one _ x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral.tower_top))

theorem preimage_number_field_extension_condition : exists_abelian_uniformization_with_period_lattice := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := exists_diagonal_algebraic_period_data Set.finite_empty
  have h := siegel_diagonal_mul_i (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : int_106.Alg_100 →+* ℂ := (IsAlgClosed.lift : int_106.Alg_100 →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := DualLieFrames.T.projective_lattice_embedding_weierstrass h
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have tor : Gal_100 e Λ (weierstrass_root_parameters 4 _) := ⟨k.diff, k.ne, k.inj, k.scalar_eq_zero_of_tangent_relation, k.exists_finite_valuation_cover_2, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, DualLieFrames.T.SchemeDifferentials.exists_lattice_repr_of_mem] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := polynomial_specialization_condition_holds_9 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => exists_preimage_of_algebraic_1 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : torsion_card_le_degree_pow (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [torsion_card_le_degree_pow, AdjointGeneratingTriple.period_pair_smul_1, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show exi_109 4 _ _ = ComplexArithmetic.K.exi_110 4 _ a from funext fun b => generic_point_eq_orbit_eval h _ b, h.four_tuple_congr,
      ← eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := exists_abelian_uniformization_1 tor
  obtain rfl : Eff_100.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := exists_additive_base_change ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _, LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (exists_kernel_vector_or_bounded_multiplier (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (DualLieFrames.T.SchemeDifferentials.exists_lattice_repr_of_mem.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end NumberFieldEmbeddings_1
