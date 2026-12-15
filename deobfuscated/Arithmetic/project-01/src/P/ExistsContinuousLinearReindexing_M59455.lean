import P.PrimeConditionOfTwoLe_M49607
import P.TorusApproximationOfLinearMaps_M98642
import P.ExistsUpperTriangularFactor_M27885

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix finite_place_sum finite_place_sum.ControlledFiberMap

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem exists_continuous_linear_reindexing (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) {φ : ι → auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)}
    (linear : ∀ i, period_matrix_compatibility Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      period_map_compatible Ω W T.toLinearMap ∧ ∀ a, T (chain_of_injective_reindexing a) = chain_of_injective_reindexing (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := exists_continuous_linear_extension (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (exists_period_complex_structure h_mem_2487) (exists_period_complex_structure hW)
  obtain ⟨M, hM⟩ := (s.polynomial_expression_bound_map_of_monomials t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.polynomial_expression_bound_map_of_monomials t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => dense_range_reindexing.induction_on (p := fun x => eve_101 W (T x) = M *ᵥ eve_101 Ω x) x
    (isClosed_eq (by unfold eve_101 complex_of_rooted_direction_system; fun_prop) (by unfold eve_101 complex_of_rooted_direction_system; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem ComplexTorusAction.character_sum_action (X : ComplexTorusAction g k Γ) (hW : Adj_101 W) {φ : ι → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)}
    (linear : ∀ i, period_matrix_compatibility W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, auxiliary_polynomial_substitution_1 (φ i a) (φ i b) = auxiliary_polynomial_substitution_1 a b)
    (exists_theta_mem_mul_with_smul_identity : ∀ x : ι → auxiliary_index_type (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ NondegenerateAdjointRepresentation _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ NondegenerateAdjointRepresentation _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : ComplexTorusAction h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (exists_theta_mem_mul_with_smul_identity x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_lift_preserving_subgroup X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.torus_approximation_of_linear_maps hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem prime_property_of_two_le (hr : 2 ≤ r) : geometric_rank_bound r := fun K _ e g k X p _ ι nd derivation_of_leibniz_1 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := exists_normalized_linear_relation X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ algebraic_valuation_subring (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := adjoint_approximation_block_diagonal fun _ : Fin 8 => X.exi_130
  obtain ⟨W, w, lin⟩ : ∃ W, Adj_101 W ∧ period_matrix_compatibility W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := scale_estimate_transform block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (chain_of_injective_reindexing a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (exists_period_complex_structure w) (exists_period_complex_structure block)
  have back : period_matrix_compatibility _ W T.symm.toLinearMap := (s'.polynomial_expression_bound_map_of_monomials s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.polynomial_expression_bound_map_of_monomials s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (proj_comp_smul_add i ∘ₗ T.toLinearMap) ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm
  let ψ (i : Fin 8) := aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aeval_eq_zero_iff_of_prime_relation q (T.symm a)) = proj_comp_smul_add i a :=
    congrArg (proj_comp_smul_add i) ((congrArg T (index_equiv_apply_symm q.symm _)).trans (T.apply_symm_apply a))
  have slice_intersection_dimension_bound (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ NondegenerateAdjointRepresentation _ := by
    simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q (z.low (aeval_eq_zero_iff_of_prime_relation q.symm a) o)
  have isometry (a b) : ∑ i, auxiliary_polynomial_substitution_1 (φ i a) (φ i b) = auxiliary_polynomial_substitution_1 a b :=
    ((pairing_eq_sum_projections _ _).symm.trans (z.sp _ _)).trans (auxiliary_substitution_eq q.symm a b)
  have reindex : period_matrix_compatibility (W.submatrix q q) W (aeval_eq_zero_iff_of_prime_relation q.symm) := by simpa using period_compatibility_reindex q.symm (W.submatrix q q)
  have down (i) : period_matrix_compatibility _ _ (φ i) := matrix_compatibility_comp reindex (matrix_compatibility_comp lin (block_diagonal_projection_compatible i))
  have up (i) : period_matrix_compatibility _ _ (ψ i) := matrix_compatibility_comp (matrix_compatibility_comp (block_diagonal_compatibility_1 (W := fun _ : Fin 8 => X.Ω) i) back) (period_compatibility_reindex q W)
  obtain ⟨Y, hY, fix⟩ := X.character_sum_action (orbit_approximation_submatrix q w) down isometry (fun x => ⟨_, fun i => pi i (flat_bound_of_surjective_tests x)⟩) low z.ne
    fun a o i => z.up _ (map_mem_integral_lattice q.symm o) i
  obtain ⟨κ, bal⟩ := prime_condition_of_two_le hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (derivation_of_leibniz_1 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, height_degree_bound_3, hN⟩ := exists_continuous_linear_reindexing X.exi_130 (orbit_approximation_submatrix q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_arg_4179, hQ'⟩ := exists_continuous_linear_reindexing X.exi_130 (orbit_approximation_submatrix q w) up d
  obtain ⟨Q, rho_sq_eq, hQ⟩ := exists_continuous_linear_reindexing (orbit_approximation_submatrix q w) X.exi_130 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [slice_intersection_dimension_bound, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨orbit_approximation_submatrix q w, ⟨height_degree_bound_3, h_arg_4179, rho_sq_eq⟩,
    fun x => dense_range_reindexing.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ IntegralPolynomials_4.mem_adjoint_representation_iff.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (map_mem_integral_lattice q.symm
      (lattice_pair_index_mem m)), reindex_lattice_embedding m ▸ hQ _⟩, one_ne_zero,
    dense_range_reindexing.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (dense_range_reindexing.prodMap dense_range_reindexing).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => dense_range_reindexing.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, slice_intersection_dimension_bound, Pi.single_apply, d₁]
  · simp only [hN, substitution_reindex, ← isometry, part]
    simp [Pi.single_apply, auxiliary_substitution_eq_1, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', substitution_reindex, ← isometry, part]
    simp [auxiliary_substitution_eq_1, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← reindex_nsmul_1]
    rw [← natCast_zsmul]
    simp

end NumberFieldEmbeddings_1
