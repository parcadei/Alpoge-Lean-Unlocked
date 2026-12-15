import P.ExistsBoundedCounterexampleCondition_M79665
import P.ExistsCommutingLatticeUnit_M10386
import P.PowMulMemOfSpanMulLe_M69269
import P.Isomorphic_M69560

namespace LinearIndependenceBounds

open RealInnerProductSpace Module

structure IntegralLatticeEmbedding {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : M →+ V)
    (d : ℕ) : Prop where
  injective : Function.Injective ι
  integral : ∀ a b, ∃ z : ℤ, ⟪ι a, ι b⟫ = z
  dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m

theorem IntegralLatticeEmbedding.lattice_condition_of_norm_data {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {ι : M →+ V} {d : ℕ} (h : IntegralLatticeEmbedding ι d) : dis_100 ι := fun a ha => by
  obtain ⟨z, hz⟩ := h.integral a a
  have h0 : 0 < ‖ι a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h.injective).2 ha)
  rw [real_inner_self_eq_norm_sq] at hz
  have h1 : 0 < z := Int.cast_pos.1 (hz ▸ pow_pos h0 2)
  rw [← one_le_sq_iff₀ h0.le, hz]
  exact_mod_cast h1

theorem IntegralLatticeEmbedding.exi_117 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : M →+ V} {d t : ℕ} (h : IntegralLatticeEmbedding ι d) (d₀ : d ≠ 0)
      (ht : finrank ℝ V ≤ t) :
    ∃ r ≤ t, ∃ x : Fin r → M, IndependentLatticeFrame ι x (d * matrix_norm_scale t) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i := by
  classical
  obtain ⟨κ, b, -, hs, hi⟩ :=
    exists_linearIndependent' ℝ fun b : {b // ‖ι b‖ ≤ (d * matrix_norm_scale t : ℕ)} => ι b
  have := hi.finite
  have := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  have basis : IndependentLatticeFrame ι (fun k => (b (e k)).1) (d * matrix_norm_scale t) := by
    refine ⟨hi.comp e e.injective, fun m => ?_, fun k => (b _).2⟩
    obtain ⟨n, n₀, hn⟩ := exi_139 ht h.lattice_condition_of_norm_data d₀ h.dual m
    rw [show Set.range (fun k => ι (b (e k))) = _ from e.surjective.range_comp fun k => ι (b k)]
    have key : ι (n • m) ∈ Submodule.span ℝ (Set.range fun k => ι (b k)) :=
      (AddSubgroup.closure_le ((Submodule.span ℝ (Set.range fun k =>
        ι (b k))).toAddSubgroup.comap ι)).2
        (fun c hc => hs.ge (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)) hn
    rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n₀)] at key
  obtain ⟨c, hc, -⟩ := basis.exists_factorial_coordinates h.lattice_condition_of_norm_data le_rfl
  exact ⟨_, hi.fintype_card_le_finrank.trans ht, _, basis, _, Nat.factorial_ne_zero _, fun m =>
    ⟨_, hc m⟩⟩

section FiniteFamilies_3
open Matrix WronskianLattices

variable {M V κ σ : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ]
  (b : Basis κ ℤ M) {ι : M →+ V} {d t T : ℕ}

omit [DecidableEq κ] in
private theorem dot_gram_mul_vec (v : κ → V) (x y : κ → ℝ) :
    x ⬝ᵥ gram ℝ v *ᵥ y = ⟪Fintype.linearCombination ℝ v x, Fintype.linearCombination ℝ v y⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right,
    dotProduct, mulVec, gram_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
private theorem gram_value_eq_norm_sq (v : κ → V) (x : κ → ℝ) :
    value_1 (gram ℝ v) x = ‖Fintype.linearCombination ℝ v x‖ ^ 2 := by
  rw [value_1, dot_gram_mul_vec, real_inner_self_eq_norm_sq]

omit [DecidableEq κ] in
private theorem basis_combination_eq_image (ι : M →+ V) (m : M) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((↑) ∘ b.equivFun m) = ι m := by
  conv_rhs => rw [← b.sum_equivFun m]
  simp only [Fintype.linearCombination_apply, Function.comp_apply, map_sum, map_zsmul,
    Int.cast_smul_eq_zsmul]

private theorem IntegralLatticeEmbedding.integral_extension_map (h : IntegralLatticeEmbedding ι d) :
    LinearIndependent ℝ fun k => ι (b k) := by
  choose g hg using h.integral
  have cast : gram ℝ (fun k => ι (b k)) = (of fun i j => g (b i) (b j)).map (↑) :=
    Matrix.ext fun i j => hg _ _
  refine det_gram_ne_zero_iff_linearIndependent.1 ?_
  rw [cast, ← Int.cast_det, Int.cast_ne_zero]
  intro e
  obtain ⟨z, z₀, hz⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨m, rfl⟩ := b.equivFun.surjective z
  have h1 := gram_value_eq_norm_sq (fun k => ι (b k)) ((↑) ∘ b.equivFun m)
  have h2 : (of fun i j => g (b i) (b j)).map (↑) *ᵥ ((↑) ∘ b.equivFun m : κ → ℝ) = 0 := by
    ext i
    exact ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans (by rw [hz]; simp)
  rw [basis_combination_eq_image, value_1, cast, h2, dotProduct_zero] at h1
  have := h.lattice_condition_of_norm_data m fun m₀ => z₀ (by simp [m₀])
  nlinarith

private theorem linear_combination_matrix_action {A : M →+ M} {B : V →ₗ[ℝ] V} (hA : ∀ m,
    ι (A m) = B (ι m)) (x : κ → ℝ) :
    Fintype.linearCombination ℝ (fun k => ι (b k)) ((LinearMap.toMatrix b b A.toIntLinearMap).map
      (↑) *ᵥ x) =
      B (Fintype.linearCombination ℝ (fun k => ι (b k)) x) := by
  rw [mulVec_eq_sum, map_sum, Fintype.linearCombination_apply ℝ _ x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [op_smul_eq_smul, map_smul, map_smul, ← hA, ← basis_combination_eq_image b ι (A (b j))]
  congr 2
  ext i
  simp [LinearMap.toMatrix_apply]

private theorem IntegralLatticeEmbedding.bounded_adjoint_lattice_of_intertwining (h : IntegralLatticeEmbedding ι d) {A : σ →
    M →+ M} {B : σ → V →ₗ[ℝ] V}
    {adj : σ → σ} (hA : ∀ a m, ι (A a m) = B a (ι m)) (adjoint : ∀ a u v, ⟪B a u, v⟫ = ⟪u,
      B (adj a) v⟫)
    (bound : ∀ a v, ‖B a v‖ ≤ T * ‖v‖) :
    BoundedAdjointLattice (fun a => LinearMap.toMatrix b b (A a).toIntLinearMap) adj T (gram ℝ fun k =>
      ι (b k)) where
  posDef := posDef_gram_iff_linearIndependent.2 (h.integral_extension_map b)
  separated z z₀ := by
    obtain ⟨m, rfl⟩ := b.equivFun.surjective z
    rw [gram_value_eq_norm_sq, basis_combination_eq_image]
    exact one_le_pow₀ (h.lattice_condition_of_norm_data m fun m₀ => z₀ (by simp [m₀]))
  adjoint a := by
    refine ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    rw [dotProduct_comm, dotProduct_comm _ x, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose,
      dot_gram_mul_vec, dot_gram_mul_vec, linear_combination_matrix_action b (hA _),
        linear_combination_matrix_action b (hA _), adjoint]
  bounded a x := by
    rw [gram_value_eq_norm_sq, gram_value_eq_norm_sq, linear_combination_matrix_action b (hA _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _) 2

private theorem IntegralLatticeEmbedding.wronskian_bounds_of_group_data [FiniteDimensional ℝ V] (h : IntegralLatticeEmbedding ι d)
    (d₀ : d ≠ 0)
    (ht : finrank ℝ V ≤ t) (hT : (d * matrix_norm_scale t) ^ 2 ≤ T) :
      WronskianValuationBounds T (gram ℝ fun k => ι (b k)) := by
  obtain ⟨r, -, x, basis, -⟩ := h.exi_117 d₀ ht
  have span : Submodule.span ℝ (Set.range fun k => ι (b k)) = Submodule.span ℝ (Set.range fun k =>
    ι (x k)) := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => basis.integral_solution_of_inverse_matrices _))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
    rw [← Fintype.range_linearCombination]
    exact ⟨_, basis_combination_eq_image b ι _⟩
  let e : κ ≃ Fin r := Fintype.equivOfCardEq <| by
    rw [← finrank_span_eq_card (h.integral_extension_map b), span,
      finrank_span_eq_card basis.independent]
  refine ⟨of fun i => b.equivFun (x (e i)), fun e₀ => ?_, fun i => ?_⟩
  · obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e₀
    have h1 : ∑ k, z (e.symm k) • x k = ∑ k, (0 : Fin r → ℤ) k • x k := b.equivFun.injective <| by
      rw [map_sum, ← e.sum_comp]
      simp only [map_smul, e.symm_apply_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        map_zero]
      exact (vecMul_eq_sum _ _).symm.trans hz
    exact z₀ (funext fun i => by simpa using congrFun (basis.integer_coefficients_unique h1) (e i))
  · refine ((gram_value_eq_norm_sq _ _).trans (congrArg (‖·‖ ^ 2) (basis_combination_eq_image b ι _))).trans_le ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (basis.short _) 2).trans ?_
    exact_mod_cast hT

end FiniteFamilies_3

theorem computable_independence_matrix : Computable order_bound := by
  have hH := WronskianLattices.matrix_size_bound_computable
  have hc := computable_matrix_norm_scale
  unfold order_bound
  fun_prop

theorem adjoint_equivariant_embedding : ∀ (M V σ : Type) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [Fintype σ]
    (A : σ → M →+ M) (B : σ → V →ₗ[ℝ] V) (adj : σ → σ) (ι ι' : M →+ V) (d t : ℕ), finrank ℝ V ≤ t →
    Fintype.card σ ≤ t → d ≠ 0 → d ≤ t → IntegralLatticeEmbedding ι d → IntegralLatticeEmbedding ι' d →
    (∀ a m, ι (A a m) = B a (ι m)) → (∀ a m, ι' (A a m) = B a (ι' m)) → (∀ a u v, ⟪B a u, v⟫ = ⟪u,
      B (adj a) v⟫) →
    (∀ a v, ‖B a v‖ ≤ t * ‖v‖) →
    ∃ u : M ≃+ M, (∀ a m, u (A a m) = A a (u m)) ∧ ∀ m,
      ‖ι' (u m)‖ ^ 2 ≤ order_bound t * ‖ι m‖ ^ 2 := by
  classical
  intro M V σ _ _ _ _ _ _ _ A B adj ι ι' d t ht hσ d₀ hd h h' hA hA' adjoint bound
  let b := Free.chooseBasis ℤ M
  have bound' : ∀ a v, ‖B a v‖ ≤ (t + (t * matrix_norm_scale t) ^ 2 : ℕ) * ‖v‖ := fun a v =>
    (bound a v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (norm_nonneg _))
  have hT : (d * matrix_norm_scale t) ^ 2 ≤ t + (t * matrix_norm_scale t) ^ 2 := le_add_left (by gcongr)
  obtain ⟨u, hu, comm, le⟩ := WronskianLattices.exists_commuting_lattice_unit
    (((h.integral_extension_map b).fintype_card_le_finrank.trans ht).trans (Nat.le_add_right _ _))
    (hσ.trans (Nat.le_add_right _ _)) (h.bounded_adjoint_lattice_of_intertwining b hA adjoint bound')
      (h'.bounded_adjoint_lattice_of_intertwining b hA' adjoint bound')
    (h.wronskian_bounds_of_group_data b d₀ ht hT) (h'.wronskian_bounds_of_group_data b d₀ ht hT)
  let f := Matrix.toLinAlgEquiv b u
  refine ⟨AddEquiv.ofBijective f.toAddMonoidHom ((End.isUnit_iff _).1
    (hu.map (Matrix.toLinAlgEquiv b))),
    fun a m => ?_, fun m => ?_⟩
  · have := congrArg (Matrix.toLinAlgEquiv b · m) (comm a)
    have e : Matrix.toLinAlgEquiv b (LinearMap.toMatrix b b (A a).toIntLinearMap) =
      (A a).toIntLinearMap :=
      Matrix.toLin_toMatrix b b _
    simp only [map_mul, e] at this
    exact this
  · have e : Matrix.mulVec (u.map ((↑) : ℤ → ℝ)) ((↑) ∘ b.equivFun m) = (↑) ∘ b.equivFun (f m) := by
      ext i
      refine ((Int.castRingHom ℝ).map_mulVec _ _ i).symm.trans ?_
      exact congrArg Int.cast (congrFun (Matrix.repr_toLin b b u m) i).symm
    have := le ((↑) ∘ b.equivFun m)
    rwa [e, gram_value_eq_norm_sq, gram_value_eq_norm_sq, basis_combination_eq_image, basis_combination_eq_image] at this

end LinearIndependenceBounds

section

open ExplicitBounds_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open NumberField IntermediateField

theorem Isomorphic_1.trdeg_quotient_of_ker_aeval {K : faltings_data} {A B : AbelianVariety_2 K} (h : Isomorphic_1 A B) :
    faltings_bound A = faltings_bound B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

end NumberFieldEmbeddings_1

end
