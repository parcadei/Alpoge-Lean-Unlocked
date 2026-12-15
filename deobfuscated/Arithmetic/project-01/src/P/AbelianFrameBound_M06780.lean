import P.InvariantPairApproximation_M88224
import P.ExistsCommonHomogeneousDenominator_M98608
import P.PrimitiveRootIffExistsEmbedding_M07807

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Module NumberField Height Eff_100 MvPolynomial

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k m n B : ℕ} {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K))} {ω c : ℂ}

theorem abelian_frame_bound (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition) (le_of_half_gap_bound : number_field_extension_condition_59)
    (residue_orbit_step : lattice_theta_function_mem_span) (cover : F.Isc_100 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (derivation_of_leibniz_1 : ∀ z ∈ K, place_action_condition n z) (good : abelian_variety_bound g n A) (c₀ : c ≠ 0) (h : X.finite_lattice_configuration (field_count_bound g k) B ω)
    (low : ∀ b, X.AlgebraicTorsionValues (field_count_bound g k) B (c • X.base_estimate_of_norm_transform b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (field_count_bound g k • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x)
    (hD : finite_height_bound b n k B + n * B * (2 * field_count_bound b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : The_100 g k m, C.theta_value_entry_nonvanishing K n ∧ C.projective_point_field_condition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.Isw_100 A ∧ (∀ a, X.map (exists_kernel_vector_or_bounded_multiplier (AdjointGeneratingTriple.up a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, exi_109 (16 * k) X.Ω (torsion_card_le_degree_pow (extension_degree_bound g k) (AdjointGeneratingTriple.up l)) a = c⁻¹ * e (C.table l a) := by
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
    funext fun l => (w₂ _ _).trans (by rw [generic_point_eq_orbit_eval X.exi_130, SeparatingFormFamily.base_estimate_of_norm_transform, ite_eq_left d]; rfl)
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
        com_123 hn derivation_of_leibniz_1 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine mem_104 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (residue_orbit_step _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.adjoint_dot_product_difference a).1 d, rfl⟩, col a d⟩))
    · rw [SeparatingFormFamily.base_estimate_of_norm_transform, ite_eq_right d]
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
theorem exists_computable_orbit_bounds {β : ℕ → ℕ} (hβ : Computable β) (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    (covers : field_coordinate_relations β) (exists_uniform_level_constants : computable_algebraic_torsion_value_bound β) (le_of_half_gap_bound : number_field_extension_condition_59) (aeval_unramified_of_derivations_eq_zero : intermediate_number_field_condition_1)
    (residue_orbit_step : lattice_theta_function_mem_span) : ∃ q H, Computable q ∧ Computable₂ H ∧ (∀ n, q n ≠ 0) ∧ uniform_polynomial_height_condition β q H := by
  obtain ⟨r, hr, covers⟩ := covers
  obtain ⟨B, hB, exists_uniform_level_constants⟩ := exists_uniform_level_constants
  have h₀ : Computable fun x : ℕ × ℕ => β x.1 := hβ.comp .fst
  have h₁ : Computable fun x : ℕ × ℕ => field_count_bound (β x.1) x.2 := by
    unfold field_count_bound polynomial_level_bound
    fun_prop
  have h₂ : Computable fun x : ℕ × ℕ => B x.1 (field_count_bound (β x.1) x.2) := hB.comp .fst h₁
  have h₃ : Computable fun x : ℕ × ℕ => finite_height_bound (β x.1) x.1 x.2 (B x.1 (field_count_bound (β x.1) x.2)) := by
    obtain ⟨s, hs, e⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = polynomial_level_bound (β x.1) (16 * x.2) :=
      ⟨_, by unfold polynomial_level_bound; fun_prop, fun _ => rfl⟩
    obtain ⟨u, hu, e'⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = B x.1 (field_count_bound (β x.1) x.2) :=
      ⟨_, h₂, fun _ => rfl⟩
    obtain ⟨t, ht, e''⟩ : ∃ t : ℕ × ℕ → ℕ, Computable t ∧ ∀ x, t x = submodule_bound_of_finite_ring_bounds (u x) (u x) :=
      ⟨_, by unfold submodule_bound_of_finite_ring_bounds; fun_prop, fun _ => rfl⟩
    simp only [finite_height_bound, ← e, ← e', ← e'']
    unfold submodule_bound_of_finite_ring_bounds
    fun_prop
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ n k, finite_height_bound (β n) n k (B n (field_count_bound (β n) k)) +
      n * B n (field_count_bound (β n) k) * (2 * field_count_bound (β n) k ^ 2) + B n (field_count_bound (β n) k) = D (n, k) :=
    ⟨_, int_106.val_166.add (int_106.val_166.add h₃ (int_106.val_166.mul (int_106.val_166.mul .fst h₂)
      (int_106.val_166.mul (.const 2) (int_106.val_166.pow h₁ (.const 2))))) h₂, fun _ _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  have h₄ : Computable fun x : ℕ × ℕ => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + (x.2 + D x + D x) := by
    fun_prop
  refine ⟨fun n => (r n).factorial, fun n k => (H (n, k) * H (n, k)) ^ H (n, k) * 2 ^ H (n, k) *
    H (n, k) ^ H (n, k) + H (n, k) + (k + D (n, k) + D (n, k)), by fun_prop, h₄, fun _ => Nat.factorial_ne_zero _,
    fun K _ n A k R ζ hn hd scaled_ball_mean_le_integral ⟨d₂, good⟩ k₀ dvd root => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) scaled_ball_mean_le_integral
  have : NeZero (extension_degree_bound (dim A) k) := ⟨by unfold extension_degree_bound polynomial_level_bound; positivity⟩
  obtain ⟨e, he⟩ := primitive_root_iff_exists_embedding.1 root
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨Y, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  obtain ⟨j, hj⟩ : (r n).factorial ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : SeparatingFormFamily (dim A) k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := exists_uniform_level_constants n (field_count_bound (β n) k) K A e _ F d₁ d₂ hK good _
    (field_count_bound (dim A) k) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, h_arg_8353, classes, table⟩ := abelian_frame_bound (X := X) frames linear
    le_of_half_gap_bound residue_orbit_step cover d₂ hn hK.1 ((aeval_unramified_of_derivations_eq_zero K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral))
    ⟨le_rfl, good⟩ c₀ h low (eq n k) (eq' (n, k))
  refine ⟨m, C, valid, small, h_arg_8353, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he, X.exi_130,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, AdjointGeneratingTriple.period_pair_smul_1, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end NumberFieldEmbeddings_1
