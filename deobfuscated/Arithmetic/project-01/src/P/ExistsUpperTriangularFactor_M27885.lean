import P.ExistsPeriodIsogenyData_M38716

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem exists_normalized_linear_relation {L : AddSubgroup (auxiliary_index_type n)} (h : L ≤ is_dependent_over_set.NondegenerateAdjointRepresentation n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, m • a ∈ L) : ∃ T l, IsSymplecticLatticeComparison L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, ∑ j, c j • proj_comp_smul_add j (T a) ∈ L := by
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
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - four_matrix_action A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, four_matrix_action_apply]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - four_matrix_action A _ i = y (_ - four_matrix_action A _ i)
  rw [map_sub, four_matrix_action_apply, four_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem exists_upper_triangular_factor (h : TorsionUniformization_1 A X π) (q : n ≃ algebraic_valuation_subring (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → auxiliary_index_type n →ₗ[ℚ] _) (l : ℕ)
    (ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] auxiliary_index_type (Fin g)), PeriodIsogenyData X π W φ l ∧ (∀ γ, ThetaLevelHypotheses A ε γ → AffineLieMorphism ε π φ γ) ∧ period_matrix_compatibility X.Ω W ψ ∧
      period_matrix_compatibility W X.Ω χ ∧ (∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := exists_normalized_linear_relation h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, Adj_101 W ∧ period_matrix_compatibility W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := scale_estimate_transform (adjoint_approximation_block_diagonal fun _ : Fin 8 => X.dyadic_quadratic_valuation_bound.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (chain_of_injective_reindexing a) :)⟩
  obtain ⟨P, J, i, s⟩ := exists_period_complex_structure w
  obtain ⟨P', J', i', s'⟩ := exists_period_complex_structure (adjoint_approximation_block_diagonal fun _ : Fin 8 => X.dyadic_quadratic_valuation_bound.sg)
  have li : period_matrix_compatibility _ W T.symm.toLinearMap := (s'.polynomial_expression_bound_map_of_monomials s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.polynomial_expression_bound_map_of_monomials s').1 lin z a).symm]
    simp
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
  have id : ∀ a, (∑ j, d j • φ j) (aeval_eq_zero_iff_of_prime_relation q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, projection_injection_single, Pi.single_apply, d₁]
  have definable_coordinate_bounds : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (map_mem_integral_lattice q.symm o)
  refine ⟨W.submatrix q q, φ, l, aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, orbit_approximation_submatrix q w, iso, fun x => ⟨_, fun i => pi i (flat_bound_of_surjective_tests x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    matrix_compatibility_comp (matrix_compatibility_comp (block_diagonal_compatibility_1 (W := fun _ : Fin 8 => X.Ω) i₀) li) (period_compatibility_reindex q W), ?_, definable_coordinate_bounds, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ definable_coordinate_bounds _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_linear_map (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, projection_sigma_linear_map]
      rfl
    · have := map_mem_integral_lattice q (k N U d u (aeval_eq_zero_iff_of_prime_relation q.symm a) (by rw [← map_nsmul]; exact map_mem_integral_lattice q.symm o))
      rwa [map_sub, index_equiv_apply_symm] at this
  · obtain ⟨_, _, _, s₁⟩ := exists_period_complex_structure (orbit_approximation_submatrix q w)
    obtain ⟨_, _, _, s₂⟩ := exists_period_complex_structure X.dyadic_quadratic_valuation_bound.sg
    exact (s₁.polynomial_expression_bound_map_of_monomials s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.polynomial_expression_bound_map_of_monomials s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, projection_injection_single]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem torsion_orbit_compatibility (h : TorsionUniformization_1 A X π) {W : Matrix n n ℂ} (w : Adj_101 W) {ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type n}
    {χ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)} (l₁ : period_matrix_compatibility X.Ω W ψ) (l₂ : period_matrix_compatibility W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) {U} {t : Fin g → _} {u : _ →+ BoundedCoefficientFamily A e} (hu : AbelianUniformizationCondition (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, is_compatible_lie_extension, q⟩, p⟩ := h.ana_103
  have o : ⊤ ≤ (u 0).derivation_compatibility_of_realizations ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (PairedCoreHypotheses.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (AnalyticGeometry.prime_specialization_of_uniformizer x).2.2 _ u _ (AnalyticGeometry.differentiable_germ_of_uniformization hu) (differentiableAt_pi.2 fun i =>
      (hu.integral_of_derivation_valuation_bounds U' (t' i)).2.differentiableAt ((hu.integral_of_derivation_valuation_bounds U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := w.exists_continuous_linear_equiv_uniformization
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have exists_uniform_adjoint_residual_bound : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => dense_range_reindexing.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (exists_kernel_vector_or_bounded_multiplier (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', ComplexArithmetic.K.eve_101]
    congr 1
  have z0 : ∀ b, j (chain_of_injective_reindexing b) = 0 ↔ ψ b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := fun b => by
    rw [← p, map_eq_zero_iff _ (point_map_injective A e rfl), k]
  have o' : ⊤ ≤ (u' 0).derivation_compatibility_of_realizations ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (PairedCoreHypotheses.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (AnalyticGeometry.prime_specialization_of_uniformizer hu).2.2 _ u' _ (AnalyticGeometry.differentiable_germ_of_uniformization x) (differentiableAt_pi.2 fun i =>
      (x.integral_of_derivation_valuation_bounds U (t i)).2.differentiableAt ((x.integral_of_derivation_valuation_bounds U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, exists_uniform_adjoint_residual_bound, ha, mulVec_mulVec, mul_nonsing_inv _ is_compatible_lie_extension.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (AdjointGeneratingTriple.is_rat_lattice_embedding (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ is_compatible_lie_extension.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_preimage_of_multiple_mem one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (AdjointGeneratingTriple.is_rat_lattice_embedding (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = chain_of_injective_reindexing (χ b) := P.injective (by rw [hN', ← o, exists_uniform_adjoint_residual_bound])
    rw [← hN] at o
    exact (z0 _).2 (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨_, (P'.injective o).trans r⟩)

end finite_place_sum.ControlledFiberMap

end
