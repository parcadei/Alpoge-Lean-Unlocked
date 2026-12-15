import P.AbelianEmbeddingCondition_M15994

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module
noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace abelian_embedding_condition

variable {n : Type} [Fintype n] [DecidableEq n]

theorem adjoint_nondegenerate_iff {L : AddSubgroup (auxiliary_index_type n)} (h : L ≤ is_dependent_over_set.NondegenerateAdjointRepresentation n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, m • a ∈ L) : ∃ T l, IsSymplecticLatticeComparison L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (algebraic_valuation_subring n) ↔ ∀ i : Fin 4, IsTraceDualFrame L (proj_comp_smul_add (i.castAdd 4) (T a)) ∧
        proj_comp_smul_add (i.natAdd 4) (T a) - ∑ j, A i j • proj_comp_smul_add (j.castAdd 4) (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_scaled_orthogonal_matrix m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : auxiliary_index_type (algebraic_valuation_subring n) →ₗ[ℚ] Fin 4 → auxiliary_index_type n := LinearMap.pi fun i => proj_comp_smul_add (σ (.inl i))
  let q : auxiliary_index_type (algebraic_valuation_subring n) →ₗ[ℚ] Fin 4 → auxiliary_index_type n := LinearMap.pi fun i => proj_comp_smul_add (σ (.inr i))
  have all : ∀ {P : auxiliary_index_type n → Prop} {a : auxiliary_index_type (algebraic_valuation_subring n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (proj_comp_smul_add i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have exists_injective_matrix_extension : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨flat_bound_of_surjective_tests fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, auxiliary_polynomial_substitution_1 a b = four_tuple_pairing (p a) (p b) + four_tuple_pairing (q a) (q b) := fun a b => by
    rw [pairing_eq_sum_projections, ← σ.sum_comp, Fintype.sum_sum_type, four_tuple_pairing_eq_sum, four_tuple_pairing_eq_sum]
    rfl
  let r := q - four_matrix_action A ∘ₗ p
  let L' : AddSubgroup (auxiliary_index_type (algebraic_valuation_subring n)) :=
    { carrier := {a | (∀ i, p a i ∈ coordinate_subgroup L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coordinate_subgroup L := fun a p b q => exists_integer_pairing (h p) (h q)
  have low : ∀ a, (∀ i, proj_comp_smul_add i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (four_matrix_action_mem A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • proj_comp_smul_add i a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n := fun a x =>
    all (P := fun y => m • y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n) (fun i => multiple_mem_adjoint_representation k (x.1 i)) fun i => multiple_mem_adjoint_representation k (by
      have := add_mem (le (x.2 i)) (four_matrix_action_mem A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : SelfDualLatticeConditions (M := ⊥) 1 m L' := ⟨m0, fun a => (orthogonal_matrix_coordinate_criterion h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := exists_injective_matrix_extension u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => nondegenerate_projection.2 fun i => map_nsmul (proj_comp_smul_add i) m a ▸ up a x i, fun g a a' x y => by
      have := nondegenerate_projection.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (proj_comp_smul_add i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : Equ_100) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ Alg_100)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_integer_basis_of_coeff_bound
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (proj_comp_smul_add i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - four_matrix_action A _ i = y (_ - four_matrix_action A _ i)
  rw [map_sub, four_matrix_action_apply, four_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

end abelian_embedding_condition

theorem abelian_embedding_holds : abelian_embedding_condition := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := abelian_embedding_condition.adjoint_nondegenerate_iff h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ algebraic_valuation_subring (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, Adj_101 W ∧ period_matrix_compatibility W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := scale_estimate_transform (adjoint_approximation_block_diagonal fun _ : Fin 8 => X.dyadic_quadratic_valuation_bound.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (chain_of_injective_reindexing a) :)⟩
  have rr : ∀ a, aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a) = a := index_equiv_apply_symm q.symm
  let φ (i : Fin 8) := (proj_comp_smul_add i ∘ₗ T.toLinearMap) ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm
  have pi : ∀ i a, φ i (aeval_eq_zero_iff_of_prime_relation q (T.symm a)) = proj_comp_smul_add i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := fun a o => by
    simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q (z.low (aeval_eq_zero_iff_of_prime_relation q.symm a) o)
  have up : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (map_mem_integral_lattice q.symm k) i
  have l1 : period_matrix_compatibility (W.submatrix q q) W (aeval_eq_zero_iff_of_prime_relation q.symm) := by
    simpa using period_compatibility_reindex q.symm (W.submatrix q q)
  have iso : OrderedFamilyIso (W.submatrix q q) X.Ω φ l := ⟨fun i => matrix_compatibility_comp l1 (matrix_compatibility_comp lin (block_diagonal_projection_compatible i)),
    fun a b => ((pairing_eq_sum_projections _ _).symm.trans (z.sp _ _)).trans (auxiliary_substitution_eq q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have la : ∀ b, b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ ↔ aeval_eq_zero_iff_of_prime_relation q.symm b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := fun b =>
    ⟨map_mem_integral_lattice q.symm, fun o => by simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, orbit_approximation_submatrix q w, iso, fun x => ⟨_, fun i => pi i (flat_bound_of_surjective_tests x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_linear_map (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, projection_sigma_linear_map]
    rfl
  · have := map_mem_integral_lattice q (k N U d u (aeval_eq_zero_iff_of_prime_relation q.symm a) (by rw [← map_nsmul]; exact map_mem_integral_lattice q.symm o))
    rwa [map_sub, index_equiv_apply_symm] at this

end w_arith.AbelianHeights_1.Dual
