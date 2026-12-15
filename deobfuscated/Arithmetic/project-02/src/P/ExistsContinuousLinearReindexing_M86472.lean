import P.DiscreteOfIntegerCoordinates_M94749
import P.LocalIntegralityBound_M94548
import P.Value_M52677
import P.TenVariableDegreeInduction_M93233
import P.EvalWeightedHomogeneousScale_M51582
import P.ExistsBoundAfterMatrixMap_M66251
import P.TorusApproximationOfLinearMaps_M74480
import P.ThetaBoundSq_M22267

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem exists_preimage_of_fixed_by_automorphisms {p : ℕ} [Fact p.Prime] (ι : base_field →+* PadicAlgCl p)
    {e : base_field →+* ℂ} (L : faltings_data)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : faltings_field_data L),
      (∀ z, σ (e z) = e (s.1 z)) → padic_galois_compatibility ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ :=
    exists_frobenius_pow_mem_of_fixed 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by
      simp
  rw [one_pow, pow_one] at hy
  have := countable_rational_alg_closure
  refine ⟨y, hy, Place_1.number_field_valuation_hypothesis_holds_1 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := exists_aut_mapping_embeddings e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem ComplexTorusAction.torus_norm_fixed_of_torsion_fixed (X : ComplexTorusAction g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : matrix_parameter_space (Fin g)}
      (ha : m • a ∈ prime_matrix_lattice _)
    (hb : m • b ∈ prime_matrix_lattice _) :
      σ.1 (theta_value_1 X.Ω (geometric_differential a) / theta_value_1 X.Ω (geometric_differential b)) = theta_value_1 X.Ω
      (geometric_differential a) / theta_value_1 X.Ω (geometric_differential b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : subgroup_level_condition X.lattice 2 0 := fun _ _ => ⟨0, by simp [matrix_parameter_pairing]⟩
  obtain ⟨d, d₀, hd⟩ :=
    even_torsion_translate_relation (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : matrix_parameter_space (Fin g)} (ha : m • a ∈ prime_matrix_lattice _) :
    σ.1 (theta_value_1 X.Ω (geometric_differential a)) = d * theta_value_1 X.Ω (geometric_differential a) := by
    obtain ⟨c, rfl⟩ := exists_smul_eq_1 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := smul_mem_of_dvd_1 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [exists_torsion_scalar_translate, stable_of_integral_pairing, real_pairing, indexing_zero, complex_phase_zero, reindex_nsmul_1,
      -nsmul_eq_mul] using action_apply_reindexed (a' := c)
      ((theta_function_space _ _ _).smul_mem d (period_condition_torsion_translate even_two dual)) (hd 0 dual) n₀ mem
        (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          nsmul_inv_smul (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem fixed_of_coprime_torsion_factors {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := exists_coprime_mul_pow_divisible (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem prime_condition_of_two_le (hr : 2 ≤ r) : geometric_rank_reduction r := fun K _ e g k X p _ ι nd derivation_of_leibniz_1 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ :=
    not_forall.1 (mt (eq_zero_of_vanishes_on_chain X.exi_130 X.exi_130.period_matrix_level_one) fun z =>
    torsion_translate_ne_zero X.exi_130 one_ne_zero 0 (funext fun a => by
      simp [exists_torsion_scalar_translate, stable_of_integral_pairing, z]))
  obtain ⟨m, m₀, hm⟩ := exists_nonzero_multiple_mem a₀
  have key (N : ℕ) (N₀ : N ≠ 0) :
    ∃ (L : faltings_data) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ prime_matrix_lattice _ →
      ∃ y, e y = theta_value_1 X.Ω (geometric_differential a) / theta_value_1 X.Ω (geometric_differential a₀) ∧ ∃ w : L,
        ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set base_field)) :=
      IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : faltings_data) := ⟨⟩
    refine ⟨_, this, fun a j ha => exists_preimage_of_fixed_by_automorphisms ι _ fun σ s h f =>
      X.torus_norm_fixed_of_torsion_fixed (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by
        positivity)
      (fun y hy => fixed_of_coprime_torsion_factors A₀ (fix _ fun z hz => ?_) (derivation_of_leibniz_1 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (smul_mem_of_dvd_1 ha (dvd_mul_left _ _)) (smul_mem_of_dvd_1 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = theta_value_1 X.Ω (geometric_differential a) / theta_value_1 X.Ω
    (geometric_differential a₀) by
    obtain ⟨N, N₀, hN⟩ := exists_nonzero_multiple_mem a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : theta_value_1 X.Ω (geometric_differential a) = theta_value_1 X.Ω (geometric_differential a₀) * e (θ a) := by
    rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := operator_compatibility.exists_algebraic_phase_lift e
  have affine_map_intertwines : EvenMatrixThetaRelations r (fun t => ι (E t)) fun a => ι (θ a) :=
    EvenMatrixThetaRelations.matrix_bound_of_split_map e.injective ι c₀ (by
      simpa only [hE, ← value] using even_theta_relations X.exi_130 r₀)
  obtain ⟨a₁, z₁, top⟩ :=
    affine_map_intertwines.theta_norm_discreteness_criterion hr (padic_norm_nat_of_not_dvd nd)
    (norm_condition_of_embedding X.exi_130 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (exists_generator_of_padic_norms ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha =>
      or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) :
    (theta_value_1 X.Ω (geometric_differential a₁))⁻¹ * theta_value_1 X.Ω (geometric_differential a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(theta_value_1 X.Ω (geometric_differential a₁))⁻¹, ⟨(r : base_field)⁻¹, mem_finite_place_subring_iff.2 (by
    simp [padic_norm_nat_of_not_dvd nd]), by simp⟩,
    fun t => ⟨E t, mem_finite_place_subring_iff.2 (norm_theta_character_eq_one affine_map_intertwines t).le, hE t⟩, fun a =>
      ⟨one_ne_zero, fun b => ⟨_, mem_finite_place_subring_iff.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := exists_residue_pair_mod_lattice r₀ hb
  have := congrArg norm (affine_map_intertwines.eve_101 (a + matrix_parameter_of_residues c) _ hc)
  rw [add_add_sub_cancel, norm_mul, norm_theta_character_eq_one affine_map_intertwines, one_mul, eq] at this
  have one : ‖ι (θ (a + matrix_parameter_of_residues c) / θ a₁)‖ = 1 := by
    rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + matrix_parameter_of_residues c) / θ a₁)⁻¹, mem_finite_place_subring_iff.2 ?_, by
    simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem exists_continuous_linear_reindexing (h_mem_2487 : is_period_matrix Ω) (hW : is_period_matrix W) {φ : ι →
    matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin h)}
    (linear : ∀ i, matrix_parameter_map_compatible Ω W (φ i)) (d : ι → ℤ) :
      ∃ T : period_coordinate_space (Fin g) →L[ℝ] period_coordinate_space (Fin h),
      period_map_compatible Ω W T.toLinearMap ∧ ∀ a, T (geometric_differential a) = geometric_differential (∑ i,
        d i • φ i a) := by
  obtain ⟨T, hT⟩ := exists_linear_map_geometric_differential (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ :=
    And.intro (exists_period_complex_structure_1 h_mem_2487) (exists_period_complex_structure_1 hW)
  obtain ⟨M, hM⟩ := (s.matrix_map_compatible_iff_commutes t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      (s.matrix_map_compatible_iff_commutes t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => dense_range_geometric_differential.induction_on (p := fun x =>
    period_vector W (T x) = M *ᵥ period_vector Ω x) x
    (isClosed_eq (by unfold period_vector complexify_vector_1; fun_prop) (by
      unfold period_vector complexify_vector_1; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem ComplexTorusAction.character_sum_action (X : ComplexTorusAction g k Γ) (hW : is_period_matrix W) {φ : ι →
    matrix_parameter_space (Fin h) →ₗ[ℚ] matrix_parameter_space (Fin g)}
    (linear : ∀ i, matrix_parameter_map_compatible W X.Ω (φ i)) (isometry : ∀ a b, ∑ i,
      matrix_parameter_pairing (φ i a) (φ i b) = matrix_parameter_pairing a b)
    (exists_theta_mem_mul_with_smul_identity : ∀ x : ι → matrix_parameter_space (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a,
      (∀ i, φ i a ∈ X.lattice) → a ∈ prime_matrix_lattice _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ prime_matrix_lattice _, ∀ i, l • φ i a ∈ X.lattice) :
      ∃ Y : ComplexTorusAction h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (exists_theta_mem_mul_with_smul_identity x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ :=
    dedekind_domain_field_condition_2.exists_equivariant_lattice_map_1 X.action (fun i =>
    (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o =>
      ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans
        ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) :=
    X.torus_approximation_of_linear_maps hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i =>
    map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem prime_property_of_two_le (hr : 2 ≤ r) : geometric_rank_bound r := fun K _ e g k X p _ ι nd derivation_of_leibniz_1 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ :=
    dedekind_domain_field_condition_2.exists_integral_block_relation X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ dedekind_domain_field_condition_2.matrix_index_space_1 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := is_period_matrix_block_diagonal fun _ : Fin 8 => X.exi_130
  obtain ⟨W, w, lin⟩ : ∃ W, is_period_matrix W ∧ matrix_parameter_map_compatible W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_pairing_preserving_differential_map z.sp
    obtain ⟨-, s, w₂⟩ := period_matrix_transform_of_pairing_preserving block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (geometric_differential a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ :=
    And.intro (exists_period_complex_structure_1 w) (exists_period_complex_structure_1 block)
  have back : matrix_parameter_map_compatible _ W T.symm.toLinearMap := (s'.matrix_map_compatible_iff_commutes s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.matrix_map_compatible_iff_commutes s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (sigma_block_projection i ∘ₗ T.toLinearMap) ∘ₗ matrix_parameter_map q.symm
  let ψ (i : Fin 8) :=
    matrix_parameter_map q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_matrix_inclusion (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (matrix_parameter_map q (T.symm a)) = sigma_block_projection i a :=
    congrArg (sigma_block_projection i) ((congrArg T (matrix_parameter_map_apply_symm q.symm _)).trans
      (T.apply_symm_apply a))
  have slice_intersection_dimension_bound (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ prime_matrix_lattice _ := by
    simpa only [matrix_parameter_map_apply_symm] using matrix_parameter_mem_lattice q
      (z.low (matrix_parameter_map q.symm a) o)
  have isometry (a b) : ∑ i, matrix_parameter_pairing (φ i a) (φ i b) = matrix_parameter_pairing a b :=
    ((pairing_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans
      (pairing_matrix_parameter_map q.symm a b)
  have reindex : matrix_parameter_map_compatible (W.submatrix q q) W (matrix_parameter_map q.symm) := by
    simpa using dedekind_domain_field_condition_2.matrix_parameter_reindex_compatible q.symm (W.submatrix q q)
  have down (i) : matrix_parameter_map_compatible _ _ (φ i) :=
    matrix_parameter_map_comp reindex (matrix_parameter_map_comp lin (block_projection_compatible i))
  have up (i) : matrix_parameter_map_compatible _ _ (ψ i) :=
    matrix_parameter_map_comp (matrix_parameter_map_comp (matrix_parameter_compatible_block_inclusion (W := fun _ : Fin 8 =>
    X.Ω) i) back) (dedekind_domain_field_condition_2.matrix_parameter_reindex_compatible q W)
  obtain ⟨Y, hY, fix⟩ :=
    X.character_sum_action (is_period_matrix_submatrix q w) down isometry (fun x =>
    ⟨_, fun i => pi i (sigma_matrix_parameter x)⟩) low z.ne
    fun a o i => z.up _ (matrix_parameter_mem_lattice q.symm o) i
  obtain ⟨κ, bal⟩ :=
    prime_condition_of_two_le hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (derivation_of_leibniz_1 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, height_degree_bound_3, hN⟩ :=
    exists_continuous_linear_reindexing X.exi_130 (is_period_matrix_submatrix q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_arg_4179, hQ'⟩ := exists_continuous_linear_reindexing X.exi_130 (is_period_matrix_submatrix q w) up d
  obtain ⟨Q, rho_sq_eq, hQ⟩ := exists_continuous_linear_reindexing (is_period_matrix_submatrix q w) X.exi_130 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by
    simp [slice_intersection_dimension_bound, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨is_period_matrix_submatrix q w,
    ⟨height_degree_bound_3, h_arg_4179, rho_sq_eq⟩,
    fun x => dense_range_geometric_differential.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by
      fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ mem_period_kernel_iff.1 (low _ fun i =>
      part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (matrix_parameter_mem_lattice q.symm
      (lattice_pair_index_mem m)), reindex_lattice_embedding m ▸ hQ _⟩, one_ne_zero,
    dense_range_geometric_differential.induction_on₂ (p := fun x y =>
      real_pairing (N x) (N y) = (1 : ℕ) * real_pairing x y)
      (isClosed_eq (by unfold real_pairing; fun_prop) (by
        unfold real_pairing; fun_prop)) fun a b => ?_,
    fun x y => (dense_range_geometric_differential.prodMap dense_range_geometric_differential).induction_on
      (p := fun x : _ × _ => real_pairing (Q' x.1) x.2 =
      (1 : ℕ) * real_pairing x.1 (Q x.2)) (x, y) (isClosed_eq (by
        unfold real_pairing; fun_prop) (by unfold real_pairing; fun_prop)) fun a => ?_,
    fun x => dense_range_geometric_differential.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by
      fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, slice_intersection_dimension_bound, Pi.single_apply, d₁]
  · simp only [hN, geometric_pairing_eq, ← isometry, part]
    simp [Pi.single_apply, matrix_pairing_eq, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', geometric_pairing_eq, ← isometry, part]
    simp [matrix_pairing_eq, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← reindex_nsmul_1]
    rw [← natCast_zsmul]
    simp

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open NumberField Matrix

variable {g k q n r s : ℕ} {F F' : period_coordinate_space (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ} {a a' : matrix_parameter_space (Fin g)}

private theorem map_reindexed_chain_eq (hq : Even q) (h' : period_function_condition_1 X.Ω X.lattice q F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
      (h : TranslatedFrame (X.action σ) n a a') :
    σ.1 (F (geometric_differential a)) = F' (geometric_differential a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.exists_finite_congruence_representatives_1 σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.difference_mem_of_theta_approx (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.exists_integer_substitution hl (h.nsmul_mem_of_mem_kernel n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.action_apply_reindexed h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (geometric_differential a'),
    stable_of_integral_pairing, reindex_add, pairing_geometric_differential, auxiliary_substitution_nsmul_left,
    ← substitution_smul_right, hz, complex_phase_eq_of_even_shift_1 (t := 0) (q * z) (by push_cast; ring), complex_phase_zero, one_mul]

private theorem eq_zero_of_vanishing_on_lattice (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (geometric_differential a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ =>
    ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by
      rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by
      positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • lattice_pair_index_1 (fun i => ⌊r ^ j / k * x.1 i⌋,
    fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [nsmul_inv_smul (by positivity)]; exact X.exponent _ (lattice_pair_index_mem _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by
    simpa [geometric_differential, lattice_pair_index_1] using key _

end

variable {K : faltings_data} [NumberField K] {e : base_field →+* ℂ}
    {X : ComplexTorusAction g k (fixing_subgroup (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : base_field →+* PadicAlgCl p}

private theorem exists_period_function_family (s₀ : s ≠ 0) (hs : Even s) (cont : X.torus_embedding_condition e) {κ : ℂ}
    (infinite_place_bounds_1 : κ ≠ 0)
    (hκ : ∀ a, κ * theta_value_1 X.Ω (geometric_differential a) ∈ (finite_place_subring ι).toSubring.map e) :
      ∃ (n : ℕ) (Φ : Fin n → period_coordinate_space (Fin g) → ℂ),
      (∀ i, period_function_condition_1 X.Ω X.lattice (s ^ 2) (Φ i) ∧
        (∀ σ, galois_period_compatibility σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (geometric_differential a) ∈ (finite_place_subring ι).toSubring.map e) ∧
      theta_function_space X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, map_aeval_eq_aeval_map_of_compatible⟩ := X.exists_equivariant_period_action s₀ hs
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  let G (b : {b : paired_residue_indices (Fin g) (s * k) // subgroup_level_condition X.lattice s (matrix_parameter_of_residues b)}) :
    theta_function_space X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.period_condition_torsion_translate hs b.2⟩
  have span : theta_function_space X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) :=
    fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.exists_even_period_witnesses s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : subgroup_level_condition X.lattice s (matrix_parameter_of_residues b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ infinite_place_bounds_1).1 (Submodule.subset_span ⟨⟨b, d⟩,
        rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ finite_place_subring ι :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← phase_int_mul, complex_phase_eq_of_even_shift_1 (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), complex_phase_zero]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (geometric_differential a) ∈ (finite_place_subring ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_,
      root (matrix_parameter_pairing (matrix_parameter_of_residues b.1) (s • a)),
      rfl⟩) (hκ (s • a + matrix_parameter_of_residues b.1)) using 1
    rw [hε, mul_left_comm, reindex_add, ← Complex.ofReal_ratCast, ← pairing_geometric_differential,
      reindex_nsmul_1]
    simp [G, exists_torsion_scalar_translate, stable_of_integral_pairing]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧
    (G b).1 (geometric_differential a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero infinite_place_bounds_1 (torsion_translate_ne_zero X.exi_130 s₀ _) (X.eq_zero_of_lattice_vanishing_1 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set base_field)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ :=
    exists_bounded_orbit_generator (e.comp (algebraMap L base_field)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := exists_action_extension (Γ := fixing_subgroup (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by
    rw [map_mul]; rfl) map_aeval_eq_aeval_map_of_compatible (G b) fun σ h => by
    have exists_intertwining_endomorphism := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.even_torsion_translate_relation s₀ hs exists_intertwining_endomorphism
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.field_eq_of_generators (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, infinite_place_bounds_1] using (hd _ b.2).smul κ))
    have v := X.action_apply_reindexed (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (exists_intertwining_endomorphism _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc,
        mul_nsmul,
        nsmul_inv_smul (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : theta_function_space X.Ω X.lattice (s ^ 2)) (h : ∀ a,
    IsAlgebraic ℚ (Ψ.1 (geometric_differential a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (geometric_differential a) ∈ (finite_place_subring ι).toSubring.map e := by
    choose z hz using fun a => torsion_conjecture.exists_preimage_of_algebraic_1 e (h a)
    have : z ∈ Submodule.span base_field (Set.range y) := by
      refine mem_104 e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ geometric_differential Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (ProjectiveCoordinateCover.one_lt_prime_real (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a =>
      ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ finite_place_subring ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (mem_finite_place_subring_iff.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, ProjectiveCoordinateCover.norm_prime_padic_alg_closure,
      inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans ProjectiveCoordinateCover.one_lt_prime_real) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m =>
    scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).is_algebraic_of_null_ratios.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.exists_smul_mem_bounded_closure a'
    obtain ⟨u, u₁, finite_index_system_data⟩ := X.exists_translated_frame_preserving_torsion (t j) (n := 2 * n) (by positivity) a'
    rw [← X.action_apply_reindexed (ρ _ (G x.1)).2 (conj _ _) n₀ (finite_index_system_data n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘
    (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ theta_function_space X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [map_aeval_eq_aeval_map_of_compatible, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem number_field_descent_property : arithmetic_geometry_comparison := by
  rintro K _ e g k X w E r s π hr s₀ hs minimal_relation_of_independent_eval derivation_of_leibniz_1 cont ⟨κ, infinite_place_bounds_1, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : faltings_field_data K) : ∃ σ : fixing_subgroup (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (exists_complex_automorphism_extending_2 e γ.1).elim fun σ h => ⟨⟨σ, by
      rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : period_function_condition_1 X.Ω X.lattice d F) (c : ∀ σ,
    galois_period_compatibility σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (geometric_differential a) = e z) (γ : faltings_field_data K)
        (f : padic_galois_compatibility E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ map_reindexed_chain_eq hd h (c σ) (r₀ j) ha
      (derivation_of_leibniz_1 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul,
      nsmul_inv_smul (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := exists_period_function_family s₀ hs cont infinite_place_bounds_1 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := fixed_orbit_coordinate_condition E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.exists_finite_congruence_representatives_1 σ (r₀ j) a
      exact ⟨⟨a', j, h.nsmul_mem_of_mem_kernel (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂,
          map_reindexed_chain_eq ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ theta_function_space X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (geometric_differential t) := by
      simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩,
      fun σ l =>
      Finset.sum_induction _ (fun F => galois_period_compatibility σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (eq_zero_of_vanishing_on_lattice (X := X) hr (sub_mem (sum_mem fun l _ =>
            Submodule.smul_mem _ _ (form l))
            (show _ ∈ theta_function_space _ _ _ from (hΦ i).1)).1.continuous_of_power_perturbation_bound fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := Place_1.number_field_valuation_hypothesis_holds_1 K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ localRing_1 w ↔ ‖E.e a‖ ≤ 1 :=
    valuation_le_one_iff_embedding_norm_le_one ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show localRing_1 w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := localRing_1 w) minimal_relation_of_independent_eval]
    refine fun q => q.exists_right_inv.elim fun b hb =>
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : base_field) * _ = 1 from congrArg (fun x : localRing_1 w =>
      ((x : K) : base_field)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), mem_finite_place_subring_iff.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : base_field) = (π : K) * (b : K) from congrArg
    (fun x : localRing_1 w => ((x : K) : base_field)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

theorem algebraic_integral_condition_holds : algebraic_integral_condition := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => iterated_derivative_bound_of_abelian_condition K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) :=
    field_property_away_from_prime hr number_field_finite_type_property integral_cover_of_local_compatibility frobenius_lift_compatible_of_iso
    (matrix_ring_condition_of_two_le hr.two_le) (prime_property_of_two_le hr.two_le) number_field_descent_property
    (prime_condition_of_two_le hr.two_le) number_field_prime_property_1 K A w
  obtain ⟨E⟩ : Nonempty (PadicPlaceEmbedding w) := (nonempty_padic_closure_embedding w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometrically_connected_of_base_change φ, ⟨φ⟩⟩

end NumberFieldEmbeddings_1

end
