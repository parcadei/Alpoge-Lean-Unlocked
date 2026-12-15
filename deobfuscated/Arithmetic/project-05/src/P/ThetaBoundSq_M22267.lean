import P.FaltingsBoundOfGoodReduction_M77699
import P.SubmoduleBoundOfFiniteRingBounds_M14940
import P.IdealBoundOfPolynomialGrowth_M10775

section

open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem exists_integral_block_relation {L : AddSubgroup (matrix_parameter_space n)}
    (h : L ≤ prime_matrix_lattice n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ prime_matrix_lattice n, m • a ∈ L) : ∃ T l, SymplecticLatticeComparison L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ prime_matrix_lattice _, ∑ j,
        c j • sigma_block_projection j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_four_square_similitude m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : matrix_parameter_space (matrix_index_space_1 n) →ₗ[ℚ] Fin 4 → matrix_parameter_space n :=
    LinearMap.pi fun i => sigma_block_projection (σ (.inl i))
  let q : matrix_parameter_space (matrix_index_space_1 n) →ₗ[ℚ] Fin 4 → matrix_parameter_space n :=
    LinearMap.pi fun i => sigma_block_projection (σ (.inr i))
  have all : ∀ {P : matrix_parameter_space n → Prop} {a : matrix_parameter_space (matrix_index_space_1 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (sigma_block_projection i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have exists_injective_matrix_extension : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨sigma_matrix_parameter fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, matrix_parameter_pairing a b = fourfold_matrix_pairing (p a) (p b) + fourfold_matrix_pairing (q a) (q b) :=
    fun a b => by
    rw [pairing_eq_sum_blocks, ← σ.sum_comp, Fintype.sum_sum_type, pairing_eq_sum,
      pairing_eq_sum]
    rfl
  let r := q - four_tuple_matrix_action A ∘ₗ p
  let L' : AddSubgroup (matrix_parameter_space (matrix_index_space_1 n)) :=
    { carrier := {a | (∀ i, p a i ∈ period_subgroup_transform L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ period_subgroup_transform L :=
    fun a p b q => lattice_pairing_integral (h p) (h q)
  have low : ∀ a, (∀ i, sigma_block_projection i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (four_tuple_action_mem A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • sigma_block_projection i a ∈ prime_matrix_lattice n := fun a x =>
    all (P := fun y => m • y ∈ prime_matrix_lattice n) (fun i =>
      nsmul_mem_prime_lattice_1 k (x.1 i)) fun i =>
        nsmul_mem_prime_lattice_1 k (by
      have := add_mem (le (x.2 i)) (four_tuple_action_mem A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : SelfDualPeriodLattice (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (lattice_membership_of_four_square_similitude h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := exists_injective_matrix_extension u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_prime_lattice_iff_blocks.2 fun i => map_nsmul (sigma_block_projection i) m a ▸ up a x i,
      fun g a a' x y => by
      have := mem_prime_lattice_iff_blocks.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (sigma_block_projection i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : padic_galois_group) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ rational_alg_closure)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_isometry_of_self_dual_lattice
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (sigma_block_projection i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - four_tuple_matrix_action A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, four_tuple_matrix_action_apply]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - four_tuple_matrix_action A _ i = y (_ - four_tuple_matrix_action A _ i)
  rw [map_sub, four_tuple_matrix_action_apply, four_tuple_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem exists_compatible_period_matrix (h : TorsionUniformization A X π) (q : n ≃ matrix_index_space_1 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → matrix_parameter_space n →ₗ[ℚ] _) (l : ℕ)
    (ψ : matrix_parameter_space (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] matrix_parameter_space (Fin g)), PeriodMatrixCompatibility X π W φ l ∧
      (∀ γ, extension_data_condition A ε γ → matrix_embedding_compatibility ε π φ γ) ∧ matrix_parameter_map_compatible X.Ω W ψ ∧
      matrix_parameter_map_compatible W X.Ω χ ∧ (∀ a ∈ prime_matrix_lattice _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ prime_matrix_lattice _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := exists_integral_block_relation h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, is_period_matrix W ∧ matrix_parameter_map_compatible W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_pairing_preserving_differential_map z.sp
    obtain ⟨-, s, w₂⟩ :=
      period_matrix_transform_of_pairing_preserving (is_period_matrix_block_diagonal fun _ : Fin 8 =>
      X.dyadic_quadratic_valuation_bound.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (geometric_differential a) :)⟩
  obtain ⟨P, J, i, s⟩ := exists_period_complex_structure_1 w
  obtain ⟨P', J', i', s'⟩ :=
    exists_period_complex_structure_1 (is_period_matrix_block_diagonal fun _ : Fin 8 => X.dyadic_quadratic_valuation_bound.sg)
  have li : matrix_parameter_map_compatible _ W T.symm.toLinearMap := (s'.matrix_map_compatible_iff_commutes s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.matrix_map_compatible_iff_commutes s').1 lin z a).symm]
    simp
  have rr : ∀ a, matrix_parameter_map q.symm (matrix_parameter_map q a) = a := matrix_parameter_map_apply_symm q.symm
  let φ (i : Fin 8) := (sigma_block_projection i ∘ₗ T.toLinearMap) ∘ₗ matrix_parameter_map q.symm
  have pi : ∀ i a, φ i (matrix_parameter_map q (T.symm a)) = sigma_block_projection i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ prime_matrix_lattice _ := fun a o => by
    simpa only [matrix_parameter_map_apply_symm] using matrix_parameter_mem_lattice q
      (z.low (matrix_parameter_map q.symm a) o)
  have up : ∀ a ∈ prime_matrix_lattice _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (matrix_parameter_mem_lattice q.symm k) i
  have l1 : matrix_parameter_map_compatible (W.submatrix q q) W (matrix_parameter_map q.symm) := by
    simpa using matrix_parameter_reindex_compatible q.symm (W.submatrix q q)
  have iso : PeriodPairingDecomposition (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => matrix_parameter_map_comp l1 (matrix_parameter_map_comp lin (block_projection_compatible i)),
    fun a b => ((pairing_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans
      (pairing_matrix_parameter_map q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (matrix_parameter_map q (T.symm (sigma_matrix_inclusion (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, project_block_inclusion, Pi.single_apply, d₁]
  have definable_coordinate_bounds : ∀ a ∈ prime_matrix_lattice _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (matrix_parameter_mem_lattice q.symm o)
  refine ⟨W.submatrix q q, φ, l, matrix_parameter_map q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_matrix_inclusion
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, is_period_matrix_submatrix q w, iso, fun x =>
      ⟨_, fun i => pi i (sigma_matrix_parameter x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    matrix_parameter_map_comp (matrix_parameter_map_comp (matrix_parameter_compatible_block_inclusion (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (matrix_parameter_reindex_compatible q W), ?_, definable_coordinate_bounds, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ definable_coordinate_bounds _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.exists_linear_lift_on_torsion h f
    refine ⟨c, c0, fun N U d u =>
      ⟨matrix_parameter_map q ∘ₗ T.symm.toLinearMap ∘ₗ block_diagonal_linear_map (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ matrix_parameter_map q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, sigma_block_projection_map]
      rfl
    · have := matrix_parameter_mem_lattice q (k N U d u (matrix_parameter_map q.symm a) (by
        rw [← map_nsmul]; exact matrix_parameter_mem_lattice q.symm o))
      rwa [map_sub, matrix_parameter_map_apply_symm] at this
  · obtain ⟨_, _, _, s₁⟩ := exists_period_complex_structure_1 (is_period_matrix_submatrix q w)
    obtain ⟨_, _, _, s₂⟩ := exists_period_complex_structure_1 X.dyadic_quadratic_valuation_bound.sg
    exact (s₁.matrix_map_compatible_iff_commutes s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.matrix_map_compatible_iff_commutes s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, project_block_inclusion]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem inverse_parameter_map_lattice_compatibility (h : TorsionUniformization A X π) {W : Matrix n n ℂ}
    (w : is_period_matrix W) {ψ : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space n}
    {χ : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)} (l₁ : matrix_parameter_map_compatible X.Ω W ψ)
      (l₂ : matrix_parameter_map_compatible W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ prime_matrix_lattice _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ prime_matrix_lattice _) {U} {t : Fin g → _} {u : _ →+ complex_realization_1 A e}
      (hu : AbelianExponentialMap (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, is_compatible_lie_extension, q⟩, p⟩ := h.ana_103
  have o : ⊤ ≤ (u 0).point_morphism ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (variety_complexity A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (exponential_kernel_span x).2.2 _ u _ (pointed_section_of_abelian_exponential hu)
      (differentiableAt_pi.2 fun i =>
      (hu.integral_of_derivation_valuation_bounds U' (t' i)).2.differentiableAt ((hu.integral_of_derivation_valuation_bounds U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  obtain ⟨P', hP'⟩ := w.exists_period_linear_equiv
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have exists_uniform_adjoint_residual_bound : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => dense_range_geometric_differential.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (period_lattice_vector (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', period_vector]
    congr 1
  have z0 : ∀ b, j (geometric_differential b) = 0 ↔ ψ b ∈ prime_matrix_lattice _ := fun b => by
    rw [← p, map_eq_zero_iff _ (map_abelian_variety_points_injective A e rfl), k]
  have o' : ⊤ ≤ (u' 0).point_morphism ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (variety_complexity A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (exponential_kernel_span hu).2.2 _ u' _ (pointed_section_of_abelian_exponential x)
      (differentiableAt_pi.2 fun i =>
      (x.integral_of_derivation_valuation_bounds U (t i)).2.differentiableAt ((x.integral_of_derivation_valuation_bounds U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, exists_uniform_adjoint_residual_bound, ha, mulVec_mulVec, mul_nonsing_inv _ is_compatible_lie_extension.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      exists_differential_of_admissible_periods (period_lattice_vector_condition (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (mem_period_kernel_iff.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ is_compatible_lie_extension.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_preimage_of_multiple_mem_lattice one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := mem_period_kernel_iff.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      exists_differential_of_admissible_periods (period_lattice_vector_condition (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = geometric_differential (χ b) := P.injective (by rw [hN', ← o, exists_uniform_adjoint_residual_bound])
    rw [← hN] at o
    exact (z0 _).2 (mem_period_kernel_iff.2 ⟨_, (P'.injective o).trans r⟩)

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open NumberField Module Real

theorem computable_number_field_degree_bound : Computable number_field_degree_bound_5 := by
  have hc : Computable IdealMatrices.number_field_degree_bound := by
    unfold IdealMatrices.number_field_degree_bound
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (IdealMatrices.computable_tower_constant.comp hc)

theorem period_log_height_discriminant_bound.le {g M n B : ℕ} {C : ℕ → ℕ} (h : period_log_height_discriminant_bound g M C) (hB : ∀ k ≤ number_field_degree_bound_5 n,
    C k ≤ B) {L : padic_galois_group}
    [NumberField L] (y : AlgebraicPeriodData g M L) (deg : finrank ℚ L ≤ IdealMatrices.number_field_degree_bound n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (scaled_ball_mean_le_integral : log |(discr L : ℝ)| ≤ IdealMatrices.towerConst_1 (IdealMatrices.number_field_degree_bound n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (number_field_degree_bound_5 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ IdealMatrices.number_field_degree_bound n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, number_field_degree_bound_5, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (IdealMatrices.number_field_degree_bound n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem theta_bound_sq : number_field_ideal_condition_15 := by
  refine ⟨_, computable_number_field_degree_bound, ?_⟩
  rintro _ M d B C hM h_loc_9582 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : rational_alg_closure →+* ℂ, e.comp (algebraMap K rational_alg_closure) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K rational_alg_closure := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : rational_alg_closure →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, ρ, k⟩ :=
    dedekind_domain_field_condition_2.exists_torsion_uniformization (g := faltings_bound A) (dedekind_domain_field_condition_2.proper_model A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_817, h_le_1374, h_le_1766⟩ :=
    dedekind_domain_field_condition_2.exists_compatible_period_matrix (n := Fin (8 * faltings_bound A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    dedekind_domain_field_condition_2.inverse_parameter_map_lattice_compatibility k z.sg z₂ z₃ h_le_1374 h_le_817 h_le_1766 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, scaled_ball_mean_le_integral⟩ :=
    faltings_bound_of_good_reduction (n := faltings_bound A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) scaled_ball_mean_le_integral⟩

theorem number_field_computability_1 : computable_uniform_ideal_bound := by
  refine ⟨_, computable_number_field_degree_bound, ?_⟩
  rintro _ M d m B C hM h_loc_9582 hm h hB K _ A S σ U t u Ω N hK rfl good x h_mem_2487 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (g := faltings_bound A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN hm ker exp
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ :=
    faltings_bound_of_good_reduction (n := faltings_bound A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good (b.period_compatibility_of_lattice hm q) (by omega) hm (by
      omega) fun _ => b.compatibility_of_fixes_torsion hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) scaled_ball_mean_le_integral⟩

end NumberFieldEmbeddings_1

end
