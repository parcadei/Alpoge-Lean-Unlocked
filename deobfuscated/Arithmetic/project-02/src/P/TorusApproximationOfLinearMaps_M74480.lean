import P.FaltingsBoundOfGoodReduction_M77699
import P.EvalWeightedHomogeneousScale_M55301
import P.ExistsAlgebraicallyClosedLift_M91982

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module

variable {K M : padic_galois_group} [NumberField K] [NumberField M] {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ}

theorem exists_matrix_and_linear_forms {A : ProperIntegralVariety K} {X : AlgebraicThetaData M e ε (Fin g)}
    {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n : Type}
    [Fintype n] [DecidableEq n] (h : dedekind_domain_field_condition_2.TorsionUniformization A X π) (q : n ≃ dedekind_domain_field_condition_2.matrix_index_space_1
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → matrix_parameter_space n →ₗ[ℚ] _) (l : ℕ) (ψ : matrix_parameter_space (Fin g) →ₗ[ℚ] _),
      dedekind_domain_field_condition_2.PeriodMatrixCompatibility X π W φ l ∧
      (∀ γ, dedekind_domain_field_condition_2.extension_data_condition A ε γ → dedekind_domain_field_condition_2.matrix_embedding_compatibility ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ prime_matrix_lattice _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := dedekind_domain_field_condition_2.exists_symplectic_lattice_comparison_2 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, is_period_matrix W ∧ matrix_parameter_map_compatible W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_pairing_preserving_differential_map z.sp
    obtain ⟨-, s, w₂⟩ :=
      period_matrix_transform_of_pairing_preserving (is_period_matrix_block_diagonal fun _ : Fin 8 =>
      X.dyadic_quadratic_valuation_bound.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (geometric_differential a) :)⟩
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
    simpa using dedekind_domain_field_condition_2.matrix_parameter_reindex_compatible q.symm (W.submatrix q q)
  have iso : PeriodPairingDecomposition (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => matrix_parameter_map_comp l1 (matrix_parameter_map_comp lin (block_projection_compatible i)),
    fun a b => ((pairing_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans
      (pairing_matrix_parameter_map q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, matrix_parameter_map q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_matrix_inclusion
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, is_period_matrix_submatrix q w, iso, fun x => ⟨_, fun i => pi i (sigma_matrix_parameter x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.exists_linear_lift_on_torsion h f
    refine ⟨c, c0, fun N U d u =>
      ⟨matrix_parameter_map q ∘ₗ T.symm.toLinearMap ∘ₗ block_diagonal_linear_map (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ matrix_parameter_map q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, sigma_block_projection_map]
      rfl
    · have := matrix_parameter_mem_lattice q (k N U d u (matrix_parameter_map q.symm a) (by
        rw [← map_nsmul]; exact matrix_parameter_mem_lattice q.symm o))
      rwa [map_sub, matrix_parameter_map_apply_symm] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, project_block_inclusion, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using matrix_parameter_mem_lattice q.symm o

theorem mem_normalized_automorphism_of_fixed (Y : AlgebraicThetaData K e ε (Fin g)) :
    ∃ X : ComplexTorusAction g 1 (fixing_subgroup (e '' K)),
    X.lattice = prime_matrix_lattice _ ∧ ∀ a : matrix_parameter_space (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : matrix_parameter_space (Fin g) ⧸ X.lattice) ∈ X.nor_100 := by
  choose s hs using fun σ : fixing_subgroup (e '' K) =>
    exists_induced_field_map e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : fixing_subgroup (e '' K) →* number_field_extension_data_1 K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, period_operator_condition ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ prime_matrix_lattice _ →
      TranslatedFrame (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ prime_matrix_lattice _ ∧ ∃ l ∈ prime_matrix_lattice _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.measure_estimate_of_continuous_graph.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : matrix_parameter_space (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (exists_nonzero_residue_sum Y.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  let F (a : period_coordinate_space (Fin g)) := Y.c⁻¹ * theta_value_1 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (geometric_differential a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, geometric_differential_smul_1]
    rfl
  have form : period_function_condition_1 Y.Ω (prime_matrix_lattice _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.dyadic_quadratic_valuation_bound.sg.period_matrix_level_one
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, complexify_smul, period_map_real_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := mem_period_kernel_iff.1 hl
    have := congrFun (theta_double_period Y.dyadic_quadratic_valuation_bound.sg m) ((2 : ℝ) • a)
    simp only [F, stable_of_integral_pairing, hm, smul_add, real_pairing_smul_left_1,
      real_pairing_smul_right_2] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, prime_matrix_lattice _, Y.Φ.comp res, Y.dyadic_quadratic_valuation_bound.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨n, n₀, hn⟩ := exists_nonzero_smul_mem_matrix_set b
    replace hm := prime_lattice_smul_transfer (dvd_mul_right m n) hm
    replace hn := prime_lattice_smul_transfer (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨transform_germ_index, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := lattice_pairing_integral hl ub
    obtain ⟨y, hy⟩ := lattice_pairing_integral transform_germ_index hl'
    obtain ⟨z, hz⟩ := lattice_pairing_integral hl hl'
    rw [← Y.dyadic_quadratic_valuation_bound.ex, hs, (act.2 a (prime_lattice_smul_transfer (dvd_mul_right _ _) hm)).2 b
      (prime_lattice_smul_transfer (dvd_mul_right _ _) hn), Y.dyadic_quadratic_valuation_bound.ex]
    generalize m * n = N at hx hy
    refine (complex_phase_eq_of_even_shift_1 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [matrix_parameter_pairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := exists_nonzero_residue_sum Y.dyadic_quadratic_valuation_bound 0
    obtain ⟨a, ha⟩ := exists_smul_eq_1 two_ne_zero (matrix_parameter_of_residues b)
    exact hb (by rw [ha]; simp [algebraic_matrix_pairing,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := exists_nonzero_smul_mem_matrix_set a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨transform_germ_index, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := lattice_pairing_integral hl transform_germ_index
  rw [value, hs,
    (act.2 _ (prime_lattice_smul_transfer (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (geometric_differential (U a)), stable_of_integral_pairing,
      geometric_differential_add, complex_phase_eq_of_even_shift_1 (t := 0) (4 * x), complex_phase_zero,
    one_mul]
  replace hx := (geometric_pairing_eq _ _).trans (congrArg _ hx)
  rw [geometric_differential_smul_1, real_pairing_smul_right_2] at hx
  rw [geometric_differential_smul_1, real_pairing_smul_left_1]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem index_ne_zero_and_le_finrank :
    (fixing_subgroup (e '' K)).index ≠ 0 ∧ (fixing_subgroup (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ fixing_subgroup (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K rational_alg_closure)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem number_field_matrix_condition_holds_2 : fixed_torsion_bound_by_torus_action := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, π, k⟩ :=
    dedekind_domain_field_condition_2.exists_torsion_uniformization (g := faltings_bound A) (dedekind_domain_field_condition_2.proper_model A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_matrix_and_linear_forms (n := Fin (8 * faltings_bound A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, log_106, -⟩ :=
    IdealMatrices.exi_133 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, complex_phase, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_loc_9582 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := finite_nsmul_kernel arithmetic_geometry_principle_1
    (dedekind_domain_field_condition_2.proper_model A) h_loc_9582
  obtain ⟨L, _, le₂, logarithmic_constant_1, fix⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A))).comp
      (exists_algebraically_closed_lift le₁)) fin
    ((arithmetic_geometry_principle_1 _ (dedekind_domain_field_condition_2.proper_model A) _ h_loc_9582).2.le.trans
      (Nat.pow_le_pow_right h_loc_9582.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((exists_finite_fixing_set fin).imp fun S k γ => k (exists_algebraically_closed_lift le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.lifted_constraint_subspace (le₁.trans le₂) fun γ => lift _ ⟨(fix (exists_algebraically_closed_lift le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, exists_kernel_vector_or_bounded_multiplier, int_109⟩ := mem_normalized_automorphism_of_fixed Y
  choose! a ha using k.exists_theta_mem_mul_with_smul_identity
  refine ⟨_, Z, index_ne_zero_and_le_finrank.1, index_ne_zero_and_le_finrank.2.trans (logarithmic_constant_1.trans (Nat.mul_le_mul_left _ (log_106.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => int_109 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, exists_kernel_vector_or_bounded_multiplier, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem ComplexTorusAction.torus_approximation_of_linear_maps (X : ComplexTorusAction g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : is_period_matrix W) {ι : Type} [Fintype ι]
    {φ : ι → matrix_parameter_space (Fin h) →ₗ[ℚ] matrix_parameter_space (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      period_vector X.Ω (geometric_differential (φ i a)) = N *ᵥ period_vector W (geometric_differential a))
        (isometry : ∀ a b, ∑ i, matrix_parameter_pairing (φ i a) (φ i b) = matrix_parameter_pairing a b)
    {L : AddSubgroup (matrix_parameter_space (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (matrix_parameter_space (Fin h) ⧸ L)} (h_loc_23683 : ∀ a a' : matrix_parameter_space (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : matrix_parameter_space (Fin g)) = (l • φ i a' : matrix_parameter_space (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', TranslatedFrame u n a a' → TranslatedFrame u n b b' →
      σ.1 (complex_phase (matrix_parameter_pairing a b : ℚ)) = complex_phase (matrix_parameter_pairing a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', period_function_condition_1 W L (r ^ 2) F ∧ period_function_condition_1 W L (r ^ 2) F' ∧
        galois_period_compatibility σ.1 u F F' := by
  have power (f : ι → ℂ) : complex_phase (∑ i, f i) = ∏ i, complex_phase (f i) := by
    rw [complex_phase, Finset.mul_sum, Complex.exp_sum]
    rfl
  have mat_109 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : TranslatedFrame u ((∏ i, n i) * l) a a')
    (i) :
      TranslatedFrame (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine TranslatedFrame.integral_condition_of_dvd z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [TranslatedFrame, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_loc_23683 _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using mat_109 n n₀ 1 ha i) (by
      simpa using mat_109 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (eq_zero_of_vanishes_on_chain X.exi_130 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (exists_nonzero_smul_mem_matrix_set t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.exists_finite_congruence_representatives_1 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := TranslatedFrame.integral_condition_of_dvd (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [TranslatedFrame, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => exists_linear_map_geometric_differential ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * real_pairing (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * real_pairing x
    y :=
    dense_range_geometric_differential.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * real_pairing (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * real_pairing x y)
      (isClosed_eq (by unfold real_pairing; fun_prop) (by
        unfold real_pairing; fun_prop)) (fun a b => by
        simp only [hT, geometric_pairing_eq]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [matrix_pairing_eq, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : period_function_condition_1 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      period_function_condition_1 W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        stable_of_integral_pairing (r ^ 2 : ℕ) (geometric_differential x) G (T i a) := by
    have small := period_function_condition_1.base_estimate_of_norm_transform (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.exi_130
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := lattice_pairing_integral_1 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, matrix_pairing_eq,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨period_transformation_law.witt_filtration_finset_prod hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.exi_130) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => dense_range_geometric_differential.induction_on (p := fun x =>
        period_vector X.Ω (T i x) =
        ((m * l) • A i) *ᵥ period_vector W x) x (isClosed_eq (by
          unfold period_vector complexify_vector_1; fun_prop) (by
            unfold period_vector complexify_vector_1; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' geometric_differential geometric_differential_add) _ _)
    rw [stable_of_integral_pairing, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (complex_phase_ne_zero _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => galois_period_height_transfer hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (mat_109 n n₀ _ ha i)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g : ℕ}

private def auxiliary_polynomial_bounds_pow (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] matrix_parameter_space (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem period_vector_eq_matrix_mul_vec (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    period_vector Ω (geometric_differential (auxiliary_polynomial_bounds_pow g x)) = period_matrix_1 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem pairing_eq_negative_symplectic_form (x y) :
    matrix_parameter_pairing (auxiliary_polynomial_bounds_pow g x) (auxiliary_polynomial_bounds_pow g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [auxiliary_polynomial_bounds_pow, matrix_parameter_pairing, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem adjoint_membership_iff_integral_coordinates {x} : auxiliary_polynomial_bounds_pow g x ∈ prime_matrix_lattice _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [prime_matrix_lattice, auxiliary_polynomial_bounds_pow, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem proper_idempotent_condition {Ω N : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : is_period_matrix Ω)
    {p : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)}
    (linear : ∀ a, period_vector Ω (geometric_differential (p a)) = N *ᵥ period_vector Ω (geometric_differential a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ prime_matrix_lattice _, d • p l ∈ prime_matrix_lattice _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : matrix_parameter_space (Fin h) →ₗ[ℚ] matrix_parameter_space (Fin g))
      (ψ : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin h)), is_period_matrix W ∧
        (∀ a, period_vector Ω (geometric_differential (φ a)) = M *ᵥ period_vector W (geometric_differential a)) ∧
      (∀ a b, matrix_parameter_pairing (φ a) (φ b) = matrix_parameter_pairing a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ prime_matrix_lattice _ → a ∈ prime_matrix_lattice _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, auxiliary_polynomial_bounds_pow g (E *ᵥ x) = p (auxiliary_polynomial_bounds_pow g x) :=
    ⟨LinearMap.toMatrix' ((auxiliary_polynomial_bounds_pow g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (adjoint_membership_iff_integral_coordinates (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (adjoint_membership_iff_integral_coordinates.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have block_sum_equiv : E * E = E := ext_iff_mulVec.2 fun x => (auxiliary_polynomial_bounds_pow g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    period_matrix_of_scaled_idempotent (Rat.castHom ℂ)
    (N := N) (e := e) h_mem_2487 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, block_sum_equiv, Nat.cast_smul_eq_nsmul])) (by
      have : period_matrix_1 Ω * E.map ((↑) : ℚ → ℂ) = N * period_matrix_1 Ω := by
        ext a b
        have := linear (auxiliary_polynomial_bounds_pow g (Pi.single b 1))
        rw [← hE, period_vector_eq_matrix_mul_vec, period_vector_eq_matrix_mul_vec, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, auxiliary_polynomial_bounds_pow g ∘ₗ Φ.mulVecLin ∘ₗ (auxiliary_polynomial_bounds_pow h).symm,
    auxiliary_polynomial_bounds_pow h ∘ₗ Ψ.mulVecLin ∘ₗ (auxiliary_polynomial_bounds_pow g).symm, hW, (auxiliary_polynomial_bounds_pow h).surjective.forall.2 fun x => ?_,
    (auxiliary_polynomial_bounds_pow h).surjective.forall₂.2 fun x y => ?_, (auxiliary_polynomial_bounds_pow g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (auxiliary_polynomial_bounds_pow h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((auxiliary_polynomial_bounds_pow h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, period_vector_eq_matrix_mul_vec,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, pairing_eq_negative_symplectic_form]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (adjoint_membership_iff_integral_coordinates (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact adjoint_membership_iff_integral_coordinates.2 (int x n hn)

theorem exists_descended_action {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (der_100 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using der_100
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem number_field_condition_holds_4 : number_field_condition_27 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ prime_matrix_lattice (Fin g)) : (c * k) • p l ∈ prime_matrix_lattice _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    proper_idempotent_condition X.exi_130 hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : matrix_parameter_space (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_descended_action X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.der_100 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.torus_approximation_of_linear_maps hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (mem_of_integral_substitutions fun m hm =>
      (exists_integer_substitution (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, auxiliary_substitution_nsmul_left, hp.adjoint, keep, substitution_smul_right]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end NumberFieldEmbeddings_1

end
