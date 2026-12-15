import P.NormalizedCoeffAutomorphism_M27027

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Module NumberField Height Eff_100 MvPolynomial

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k m n B : ℕ} {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K))} {ω c : ℂ} {ψ : Fin m → V (Fin g) → ℂ}

theorem SeparatingFormFamily.TranslationInvariantForms.exists_common_homogeneous_denominator (s : X.TranslationInvariantForms ψ) {r M B' : ℕ} (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (h : X.finite_lattice_configuration M B ω) (low : ∀ i, X.AlgebraicTorsionValues M B' (ψ i)) : ∃ S : List ((Fin r → Fin m) → Alg_100), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (submodule_bound_of_finite_ring_bounds B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span Alg_100 {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent Alg_100 {Q : (Fin r → Fin m) → Alg_100 |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (submodule_bound_of_finite_ring_bounds B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span Alg_100 {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, finite_index_system_data⟩ := s.algebraic_embedding_descent M₀ hM h low (e.comp (algebraMap K Alg_100))
      (fun _ => mem_embedding_range_of_fixed e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at finite_index_system_data
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, finite_index_system_data μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem SeparatingFormFamily.exists_bounded_chart {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : Equ_100) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.base_estimate_of_norm_transform b x ∧ ArithmeticComplexityBounds B (e y)) :
    ∃ (L' : Equ_100) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * exi_109 (16 * k) X.Ω (torsion_card_le_degree_pow M l) b ∧ ArithmeticComplexityBounds B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_int_mul,
      AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) 1 (by push_cast; field_simp; ring), AdjointGeneratingTriple.ex_zero_2])
  obtain ⟨L', _, le, mem, deg, -⟩ := IdealMatrices.exi_133 (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := normalized_generic_point_eq_exp X.exi_130 M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (field_range_le_of_ratios_generate r) (by
    rw [AdjointGeneratingTriple.integral_generator_mod_prime, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) (16 * k)) = 0 := by ext <;> simp [field_range_le_of_ratios_generate]
  have root : ArithmeticComplexityBounds 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' Alg_100), ⟨ζ, mem⟩ ^ j, by simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, SeparatingFormFamily.base_estimate_of_norm_transform, p0,
    if_pos (show derivation_coordinate_condition _ _ from fun _ _ => ⟨0, by simp [sym]⟩)]
  simp [trdeg_of_independent_coordinate_polynomials, sym, AdjointGeneratingTriple.ex_zero_2, theta_coefficient]

theorem SeparatingFormFamily.adjoint_dot_product_difference (b : FiniteRelationWitnesses (Fin g) (16 * k)) : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b) ↔ ∀ a : FiniteRelationWitnesses (Fin g) k,
    X.map (exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up a)) = 0 → (k : ℤ) ∣ (AdjointGeneratingTriple.up b).1 ⬝ᵥ (AdjointGeneratingTriple.up a).2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ (AdjointGeneratingTriple.up a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, sym ((16 : ℝ) • field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l) = n) ↔ (k : ℤ) ∣ (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 := by
    rw [AdjointGeneratingTriple.integral_generator_mod_prime, smul_smul, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_lattice_embedding, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def The_100.theta_table_compatible_1 (C : The_100 g k m) (A : Abe_100 K) : Prop := (∃ (e : _) (F : Com_100 A e g) (Ω : _),
  lattice_matrix_condition F.exp.ker Ω k ∧ is_etale_polynomial_presentation e C.theta_coefficient (NumberFieldEmbeddings_1.theta_coefficient 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes, ∀ t,
    AdjointGeneratingTriple.up l = (4 * extension_degree_bound g k) • (AdjointGeneratingTriple.up a + k • t) → ∀ i j (s : compatible_group_actions K),
      (∀ P : TranslatedThresholdFamily A, 4 ^ 2 • P = 0 → s • P = P) → s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem exists_bounded_abelian_variety_data (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition) (le_of_half_gap_bound : number_field_extension_condition_59)
    (residue_orbit_step : lattice_theta_function_mem_span) (cover : F.Isc_100 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (derivation_of_leibniz_1 : ∀ z ∈ K, place_action_condition n z) (good : abelian_variety_bound g n A) (c₀ : c ≠ 0) (h : X.finite_lattice_configuration (field_count_bound g k) B ω)
    (low : ∀ b, X.AlgebraicTorsionValues (field_count_bound g k) B (c • X.base_estimate_of_norm_transform b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (field_count_bound g k • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x)
    (hD : finite_height_bound b n k B + n * B * (2 * field_count_bound b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : The_100 g k m, C.theta_value_entry_nonvanishing K n ∧ C.projective_point_field_condition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.Isw_100 A ∧ C.theta_table_compatible_1 A := by
  have k₀ := X.ne_zero
  have M₀ : field_count_bound g k ≠ 0 := by
    unfold field_count_bound polynomial_level_bound
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := SeparatingFormFamily.norm_transform_of_stabilizer_fixed M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_integral_projective_family
  obtain ⟨A', ch, iso, origin, points⟩ := exists_local_uniform_crt frames linear cover s model fun i => (hψ i).is_algebraic_of_is_integral_adjoin
  have zero : X.map (field_count_bound g k • 0) = 0 := by simp
  choose o ho using fun i => mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).is_algebraic_of_null_ratios fun σ => by
    simpa using s.form_transform_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := polynomial_level_bound_mono (N := 16 * k) (by omega) hg
  have T₀ : extension_degree_bound g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (field_count_bound g k • torsion_card_le_degree_pow (extension_degree_bound g k) l) = 0 := by
    rw [torsion_card_le_degree_pow, show field_count_bound g k = k * extension_degree_bound g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (extension_degree_bound g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀), X.exponent]
  obtain ⟨L₀, _, -, iterate_growth_rate, mem⟩ := exists_extension_of_bounded_degree e h.low.is_algebraic_of_null_ratios h.orbit
  obtain ⟨L, _, le, deg, table⟩ := X.exists_bounded_chart (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).is_algebraic_of_null_ratios fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).is_algebraic_of_null_ratios fun σ q =>
    ((s.form_transform_self σ i).map_eq_of_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.exists_common_homogeneous_denominator M₀ dvd_rfl h hψ
  have t0 : torsion_card_le_degree_pow (ν := Fin g) (extension_degree_bound g k) 0 = 0 := by ext <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier]
  have number_field_evaluation_estimate (a : FiniteRelationWitnesses (Fin g) 8) (a') (q : AdjointGeneratingTriple.up a' = (2 * k) • AdjointGeneratingTriple.up a) : e (w 0 a') = c * theta_coefficient 8 X.Ω a := by
    have : field_range_le_of_ratios_generate a' = field_range_le_of_ratios_generate a := by
      rw [AdjointGeneratingTriple.integral_generator_mod_prime, AdjointGeneratingTriple.integral_generator_mod_prime, q, ← natCast_zsmul, AdjointGeneratingTriple.period_pair_smul_1, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, generic_point_eq_orbit_eval X.exi_130, trdeg_of_independent_coordinate_polynomials, sym, AdjointGeneratingTriple.ex_zero_2, theta_coefficient, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : FiniteRelationWitnesses (Fin g) 8 => (⟨_, number_field_evaluation_estimate a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [AdjointGeneratingTriple.up])⟩ : ∃ y, e y = c * theta_coefficient 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k) => torsion_card_le_degree_pow (extension_degree_bound g k) (AdjointGeneratingTriple.up l)
  have col (a) (d : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate a)) : (e ∘ fun l => w (AdjointGeneratingTriple.up l) a) = c • R (X.base_estimate_of_norm_transform a) :=
    funext fun l => (w₂ _ _).trans (by rw [generic_point_eq_orbit_eval X.exi_130, SeparatingFormFamily.base_estimate_of_norm_transform, if_pos d]; rfl)
  have val (i) : (e ∘ fun l => v i (AdjointGeneratingTriple.up l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (polynomial_level_bound g (16 * k)) → Fin m) → Alg_100) (z : Fin m → Alg_100) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : is_etale_polynomial_presentation e y (theta_coefficient 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k)) (a : FiniteRelationWitnesses (Fin g) k) (ha : X.map (exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up a)) = 0) (t)
      (q : AdjointGeneratingTriple.up l = (4 * extension_degree_bound g k) • (AdjointGeneratingTriple.up a + k • t)) (i j) (γ : compatible_group_actions K)
      (p : ∀ P : TranslatedThresholdFamily A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (AdjointGeneratingTriple.up l) / v j (AdjointGeneratingTriple.up l)) = v i (AdjointGeneratingTriple.up l) / v j (AdjointGeneratingTriple.up l) := by
    have z (i) := cover.nor_100 (s.form_transform_self · i) (x := exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up a + k • t)) (by
      rw [AdjointGeneratingTriple.weierstrass_p_add, ← natCast_zsmul, AdjointGeneratingTriple.period_pair_smul_1, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (AdjointGeneratingTriple.up l)).trans (congrArg _ (by
        rw [q, torsion_card_le_degree_pow, ← natCast_zsmul, AdjointGeneratingTriple.period_pair_smul_1, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up a)) = 0}, fun l => w (AdjointGeneratingTriple.up l), y, fun i l => v i (AdjointGeneratingTriple.up l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [exists_kernel_vector_or_bounded_multiplier, AdjointGeneratingTriple.up])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.exi_130, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_, fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((le_of_half_gap_bound K A e g F _ k n y hn k₀ cover.lattice_condition_of_compatible_chart rep).1 good).1, fun l a ha t q i j =>
        com_123 hn derivation_of_leibniz_1 good.2 (fix l a ha t q i j)⟩, ?_, ?_, ⟨e, F, _, cover.lattice_condition_of_compatible_chart, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine mem_104 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (residue_orbit_step _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.adjoint_dot_product_difference a).1 d, rfl⟩, col a d⟩))
    · rw [SeparatingFormFamily.base_estimate_of_norm_transform, if_neg d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine mem_104 e (col a ((X.adjoint_dot_product_difference a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.integral_solution_of_inverse_matrices a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := Wei_100.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).weighted_frame_of_homogeneous_eval) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.lar_100 X.exi_130 (.mul_right (by decide) _) T₀ (by simp [extension_degree_bound]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (number_field_evaluation_estimate a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have exi_138 : (m ^ polynomial_level_bound g (16 * k)) ^ 2 * (submodule_bound_of_finite_ring_bounds B (polynomial_level_bound g (16 * k) * submodule_bound_of_finite_ring_bounds B B) + 1) *
        finrank ℚ K ≤ finite_height_bound b n k B := by
      rw [finite_height_bound, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold submodule_bound_of_finite_ring_bounds
        gcongr
    have small : m ≤ finite_height_bound b n k B ∧ n ≤ finite_height_bound b n k B ∧ submodule_bound_of_finite_ring_bounds B B ≤ finite_height_bound b n k B := by
      have := Nat.le_mul_of_pos_right (submodule_bound_of_finite_ring_bounds B B) (two_pos.trans_le hn)
      unfold finite_height_bound
      omega
    have norm_kronecker_eq_mul : extension_degree_bound g k ≤ field_count_bound b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D := (deg.trans (Nat.mul_le_mul (iterate_growth_rate.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left norm_kronecker_eq_mul _)))).trans (hD ▸ le_add_right le_add_self)
    replace len := len.trans ((Nat.le_self_pow two_ne_zero _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans exi_138)))
    have hB : finite_height_bound b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : ArithmeticComplexityBounds D (e z)) := exi_117 (algebraMap L Alg_100) ⟨z, p⟩ deg
      ((ArithmeticComplexityBounds.log_height_ratio_le_1 (i := e.comp (algebraMap L Alg_100)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)), fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i => le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ exi_117 (algebraMap K Alg_100) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((exi_138.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine The_100.Isw_100.the_101 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_auxiliary_of_orbit_approximation s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.number_field_chart_embedding M₀ dvd_rfl h hψ (e.comp (algebraMap K Alg_100))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination Alg_100 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q => hz Q q) ((ker _).1 u₀))))

attribute [local irreducible] Computable in
theorem exists_computable_equivariant_bound {β : ℕ → ℕ} (hβ : Computable β) (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    (covers : field_coordinate_relations β) (exists_uniform_level_constants : computable_algebraic_torsion_value_bound β) (le_of_half_gap_bound : number_field_extension_condition_59) (aeval_unramified_of_derivations_eq_zero : intermediate_number_field_condition_1)
    (residue_orbit_step : lattice_theta_function_mem_span) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : Equ_100) [NumberField K] n (A : Abe_100 K),
      2 ≤ n → finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → abelian_variety_bound (β n) n A →
        ∃ k m, ∃ c : The_100 (dim A) k m, c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H n) ∧ c.Isw_100 A ∧ c.theta_table_compatible_1 A := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, exists_uniform_level_constants⟩ := exists_uniform_level_constants
  have h₁ : Computable fun n => field_count_bound (β n) (k n).factorial := by
    unfold field_count_bound polynomial_level_bound
    fun_prop
  have h₂ : Computable fun n => B n (field_count_bound (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, finite_height_bound (β n) n (k n).factorial
      (B n (field_count_bound (β n) (k n).factorial)) + n * B n (field_count_bound (β n) (k n).factorial) *
        (2 * field_count_bound (β n) (k n).factorial ^ 2) + B n (field_count_bound (β n) (k n).factorial) = D n :=
    ⟨_, int_106.val_166.add (int_106.val_166.add (computable_finite_height_bound hβ (by fun_prop) h₂) (int_106.val_166.mul (int_106.val_166.mul .id h₂)
      (int_106.val_166.mul (.const 2) (int_106.val_166.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd scaled_ball_mean_le_integral ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) scaled_ball_mean_le_integral
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_uniform_level_constants n (field_count_bound (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (field_count_bound (dim A) (k n).factorial) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  exact ⟨_, exists_bounded_abelian_variety_data frames linear le_of_half_gap_bound residue_orbit_step cover d₂ hn hK.1 ((aeval_unramified_of_derivations_eq_zero K n).2 fun p _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)⟩

theorem number_field_bound_of_residue_orbit {β : ℕ → ℕ} (hβ : Computable β) (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    (covers : field_coordinate_relations β) (exists_uniform_level_constants : computable_algebraic_torsion_value_bound β) (le_of_half_gap_bound : number_field_extension_condition_59) (aeval_unramified_of_derivations_eq_zero : intermediate_number_field_condition_1)
    (residue_orbit_step : lattice_theta_function_mem_span) : effective_subfield_condition β :=
  have ⟨H, hH, h⟩ := exists_computable_equivariant_bound hβ frames linear covers exists_uniform_level_constants le_of_half_gap_bound aeval_unramified_of_derivations_eq_zero residue_orbit_step
  ⟨H, hH, fun K _ n A a b c d => have ⟨k, m, C, p, q, r, _⟩ := h K n A a b c d; ⟨k, m, C, p, q, r⟩⟩

end NumberFieldEmbeddings_1
