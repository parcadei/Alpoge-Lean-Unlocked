import P.ExistsCommonHomogeneousDenominator_M95444
import P.ExistsDerivationTestFamily_M33389

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField Height MvPolynomial

variable {K : faltings_data} [NumberField K] {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k m n B : ℕ}
    {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (integral_realization_type A (e.comp (algebraMap K base_field))) (fixing_subgroup (e '' K))} {ω c : ℂ}

theorem abelian_frame_bound (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    (le_of_half_gap_bound : number_field_extension_condition_59)
    (residue_orbit_step : lattice_theta_function_mem_span) (cover : F.Isc_100 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (derivation_of_leibniz_1 : ∀ z ∈ K, place_action_condition n z) (good : abelian_variety_bound g n A) (c₀ : c ≠ 0)
      (h : X.finite_lattice_configuration (field_count_bound g k) B ω)
    (low : ∀ b, X.AlgebraicTorsionValues (field_count_bound g k) B (c • X.base_estimate_of_norm_transform b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (field_count_bound g k • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x)
    (hD : finite_height_bound b n k B + n * B * (2 * field_count_bound b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : The_100 g k m, C.theta_value_entry_nonvanishing K n ∧
      C.projective_point_field_condition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.Isw_100 A ∧ (∀ a, X.map (period_lattice_vector (integer_series_to_laurent a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, exi_109 (16 * k) X.Ω (torsion_card_le_degree_pow (extension_degree_bound g k) (integer_series_to_laurent l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : field_count_bound g k ≠ 0 := by
    unfold field_count_bound polynomial_level_bound
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    SeparatingFormFamily.norm_transform_of_stabilizer_fixed M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_integral_projective_family
  obtain ⟨A', ch, iso, origin, points⟩ :=
    exists_local_uniform_crt frames linear cover s model fun i => (hψ i).is_algebraic_of_is_integral_adjoin
  have zero : X.map (field_count_bound g k • 0) = 0 := by simp
  choose o ho using fun i =>
    mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).is_algebraic_of_null_ratios fun σ => by
    simpa using s.form_transform_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := polynomial_level_bound_mono (N := 16 * k) (by omega) hg
  have T₀ : extension_degree_bound g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (field_count_bound g k • torsion_card_le_degree_pow (extension_degree_bound g k) l) = 0 := by
    rw [torsion_card_le_degree_pow, show field_count_bound g k = k * extension_degree_bound g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (extension_degree_bound g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, iterate_growth_rate, mem⟩ := exists_extension_of_bounded_degree e h.low.is_algebraic_of_null_ratios h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.exists_bounded_chart (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).is_algebraic_of_null_ratios fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).is_algebraic_of_null_ratios fun σ q =>
    ((s.form_transform_self σ i).map_eq_of_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.exists_common_homogeneous_denominator M₀ dvd_rfl h hψ
  have t0 : torsion_card_le_degree_pow (ν := Fin g) (extension_degree_bound g k) 0 = 0 := by ext <;> simp [torsion_card_le_degree_pow, period_lattice_vector]
  have number_field_evaluation_estimate (a : paired_residue_indices (Fin g) 8) (a') (q : integer_series_to_laurent a' = (2 * k) • integer_series_to_laurent a) :
    e (w 0 a') = c * theta_coefficient 8 X.Ω a := by
    have : residue_period_coordinates a' = residue_period_coordinates a := by
      rw [residue_vector_eq_inv_smul_period, residue_vector_eq_inv_smul_period, q,
        ← natCast_zsmul, period_lattice_vector_zsmul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, period_coordinate_eval_eq X.exi_130, stable_of_integral_pairing, real_pairing, complex_phase_zero,
      theta_coefficient, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : paired_residue_indices (Fin g) 8 =>
    (⟨_, number_field_evaluation_estimate a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [integer_series_to_laurent])⟩ : ∃ y, e y = c * theta_coefficient 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k) =>
    torsion_card_le_degree_pow (extension_degree_bound g k) (integer_series_to_laurent l)
  have col (a) (d : derivation_coordinate_condition X.map.ker ((16 : ℝ) • residue_period_coordinates a)) :
    (e ∘ fun l => w (integer_series_to_laurent l) a) = c • R (X.base_estimate_of_norm_transform a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [period_coordinate_eval_eq X.exi_130, SeparatingFormFamily.base_estimate_of_norm_transform, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (integer_series_to_laurent l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (polynomial_level_bound g (16 * k)) → Fin m) → base_field) (z : Fin m → base_field) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : is_etale_polynomial_presentation e y (theta_coefficient 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k)) (a : paired_residue_indices (Fin g) k)
    (ha : X.map (period_lattice_vector (integer_series_to_laurent a)) = 0) (t)
      (q : integer_series_to_laurent l = (4 * extension_degree_bound g k) • (integer_series_to_laurent a + k • t)) (i j)
        (γ : faltings_field_data K)
      (p : ∀ P : faltings_model_data A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (integer_series_to_laurent l) / v j (integer_series_to_laurent l)) = v i (integer_series_to_laurent l) / v j
        (integer_series_to_laurent l) := by
    have z (i) := cover.nor_100 (s.form_transform_self · i) (x := period_lattice_vector (integer_series_to_laurent a + k • t)) (by
      rw [period_lattice_vector_add, ← natCast_zsmul, period_lattice_vector_zsmul, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (integer_series_to_laurent l)).trans (congrArg _ (by
        rw [q, torsion_card_le_degree_pow, ← natCast_zsmul, period_lattice_vector_zsmul, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (period_lattice_vector (integer_series_to_laurent a)) = 0}, fun l => w (integer_series_to_laurent l), y,
    fun i l => v i (integer_series_to_laurent l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [period_lattice_vector, integer_series_to_laurent])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.exi_130, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((le_of_half_gap_bound K A e g F _ k n y hn k₀ cover.lattice_condition_of_compatible_chart rep).1 good).1, fun l a ha t q i j =>
        com_123 hn derivation_of_leibniz_1 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine mem_104 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (residue_orbit_step _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : derivation_coordinate_condition X.map.ker ((16 : ℝ) • residue_period_coordinates a)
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
    have sec := Wei_100.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).weighted_frame_of_homogeneous_eval) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.lar_100 X.exi_130 (.mul_right (by decide) _) T₀ (by
      simp [extension_degree_bound]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (number_field_evaluation_estimate a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have exi_138 : (m ^ polynomial_level_bound g (16 * k)) ^ 2 *
      (submodule_bound_of_finite_ring_bounds B (polynomial_level_bound g (16 * k) * submodule_bound_of_finite_ring_bounds B B) + 1) *
        finrank ℚ K ≤ finite_height_bound b n k B := by
      rw [finite_height_bound, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold submodule_bound_of_finite_ring_bounds
        gcongr
    have small : m ≤ finite_height_bound b n k B ∧ n ≤ finite_height_bound b n k B ∧
      submodule_bound_of_finite_ring_bounds B B ≤ finite_height_bound b n k B := by
      have := Nat.le_mul_of_pos_right (submodule_bound_of_finite_ring_bounds B B) (two_pos.trans_le hn)
      unfold finite_height_bound
      omega
    have norm_kronecker_eq_mul : extension_degree_bound g k ≤ field_count_bound b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (iterate_growth_rate.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left norm_kronecker_eq_mul _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans exi_138)))
    have hB : finite_height_bound b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : ArithmeticComplexityBounds D (e z)) := exi_117 (algebraMap L base_field) ⟨z, p⟩ deg
      ((ArithmeticComplexityBounds.log_height_ratio_le_1 (i := e.comp (algebraMap L base_field)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ exi_117 (algebraMap K base_field) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((exi_138.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine The_100.Isw_100.the_101 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_auxiliary_of_orbit_approximation s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.number_field_chart_embedding M₀ dvd_rfl h hψ (e.comp (algebraMap K base_field))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination base_field fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial EquivariantAnalyticCover

variable {K : faltings_data} {e : base_field →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : EquivariantAnalyticCover g q m C (fixing_subgroup (e '' K))} {Y' : EquivariantAnalyticCover g q m' C'
    (fixing_subgroup (e '' K))} {c : The_100 g k m}
  {c' : The_100 g k m'}

private theorem exists_separating_vector_over_base {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((operator_compatibility.linear_relations_base_change_iff φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_row_indicator {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem valuation_specialization_of_injective {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : paired_residue_indices (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), integer_series_to_laurent l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := exists_laurent_congruence (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem scaled_adjoint_embedding (l : coordinate_index_type_1 g k) :
    period_coordinate_vector_1 l = ((16 * extension_degree_bound g k : ℕ) : ℝ)⁻¹ • period_lattice_vector (integer_series_to_laurent l) := by
  rw [period_coordinate_vector_1, torsion_card_le_degree_pow, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem cover_map_eq_of_dvd (k₀ : k ≠ 0) (l : coordinate_index_type_1 g k) : ∃ l' : coordinate_index_type_1 g k,
    (∃ t, integer_series_to_laurent l' = 2 • (integer_series_to_laurent l + (8 * k * extension_degree_bound g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : EquivariantAnalyticCover g q m C Γ), q ∣ k →
        Y.cover.map (period_coordinate_vector_1 l') = Y.cover.map (2 • period_coordinate_vector_1 l) := by
  obtain ⟨l', t, h⟩ := valuation_specialization_of_injective (s := 16 * k * extension_degree_bound g k)
    (by have := extension_degree_bound_ne_zero (g := g) k₀; positivity) (2 • integer_series_to_laurent l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [scaled_lattice_embedding_bound k₀ hq h, scaled_adjoint_embedding, two_smul, two_smul, period_lattice_vector_add, smul_add]

variable {U : period_coordinate_space (Fin g) ≃ₗ[ℝ] period_coordinate_space (Fin g)}

private theorem EquivariantAnalyticCover.ComplexPeriodMap.congr {U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)}
    (h : Y.ComplexPeriodMap Y' U) {a b : period_coordinate_space (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem EquivariantAnalyticCover.ComplexPeriodMap.local_data_add_nsmul {U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)}
    (h : Y.ComplexPeriodMap Y' U) {a : period_coordinate_space (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def encard_bounded_polynomial_pairs_le (k : ℕ) (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) :
    Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k) :=
  {p | (16 * extension_degree_bound g k) • Y.cover.map (period_coordinate_vector_1 p.1) = 0 ∧
    Y'.cover.map (U (period_coordinate_vector_1 p.1)) = Y'.cover.map (period_coordinate_vector_1 p.2)}

private theorem bounded_pairs_encard_symm (h : Y.ComplexPeriodMap Y' U) (h' : Y'.ComplexPeriodMap Y U.symm) :
    Prod.swap ⁻¹' encard_bounded_polynomial_pairs_le Y Y' k U = encard_bounded_polynomial_pairs_le Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.local_data_add_nsmul hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.local_data_add_nsmul hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem graded_pair_of_lattice_comparison (v : c.theta_value_entry_nonvanishing K n) (dvd : q ∣ k) (t : Y.theta_table_compatible e c)
    (t' : Y'.theta_table_compatible e c')
    {U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} (h : Y.ComplexPeriodMap Y' U) (filtered_piece_le_homogeneous_image : ∃ G,
      Y.paired_label_condition Y' d (Y.lattice_product_comparison Y' U) G) :
    c.graded_pair_condition c' q d (encard_bounded_polynomial_pairs_le Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := extension_degree_bound_ne_zero (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * extension_degree_bound g k) • Y.cover.map (period_coordinate_vector_1 l) = 0 := by
      rw [← map_nsmul, scaled_adjoint_embedding, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show period_lattice_vector (q • x) = q • period_lattice_vector x from map_nsmul (period_lattice_hom g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := exists_period_coordinate_lift k₀ dvd (h.local_data_add_nsmul z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := filtered_piece_le_homogeneous_image
  choose w hw using fun i => closed_coefficients_in_tower (hG i)
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  have origin : ∀ i, Y.exists_derivation_test_family 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.exists_derivation_test_family, scaled_adjoint_embedding,
      show integer_series_to_laurent (0 : coordinate_index_type_1 g k) = 0 from rfl,
      period_lattice_vector_zero, smul_zero]
  obtain ⟨y, hy, y₀⟩ := exists_separating_vector_over_base e (fun z : _ × Fin m' × Fin m' => z.1 ∈ encard_bounded_polynomial_pairs_le Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (period_coordinate_vector_1 p.1) (period_coordinate_vector_1 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.exists_derivation_test_family, t'.exists_derivation_test_family] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_row_indicator _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_row_indicator _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_row_indicator _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.exists_derivation_test_family 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [sum_row_indicator _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_row_indicator _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_row_indicator _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem prescribed_factors_of_cover_eq (t : Y.theta_table_compatible e c) {s : RingAut base_field}
    {σ : fixing_subgroup (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : coordinate_index_type_1 g k}
    (h : Y.action σ (Y.cover.map (period_coordinate_vector_1 l)) = Y.cover.map (period_coordinate_vector_1 l')) :
      c.PrescribedLocalFactors s l l' := by
  obtain ⟨a, ha⟩ := exists_scalar_galois_coordinates.1 h
  simp only [t.exists_derivation_test_family, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem The_100.exists_paired_label_family (v : c.theta_value_entry_nonvanishing K n) (v' : c'.theta_value_entry_nonvanishing K n') (dvd : q ∣ k)
    (t : Y.theta_table_compatible e c)
    (t' : Y'.theta_table_compatible e c') {U : period_coordinate_space (Fin g) ≃ₗ[ℝ] period_coordinate_space (Fin g)} (h : Y.ComplexPeriodMap Y' U)
      (h' : Y'.ComplexPeriodMap Y U.symm)
    (filtered_piece_le_homogeneous_image : ∃ G, Y.paired_label_condition Y' d (Y.lattice_product_comparison Y' U) G) (h_loc_12718 : ∃ G,
      Y'.paired_label_condition Y d (Y'.lattice_product_comparison Y U.symm) G) :
    c.ValuationExtensionAxioms c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := extension_degree_bound_ne_zero (g := g) k₀
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  refine ⟨encard_bounded_polynomial_pairs_le Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    graded_pair_of_lattice_comparison v dvd t t' h filtered_piece_le_homogeneous_image, ?_⟩
  · have z : period_coordinate_vector_1 (0 : coordinate_index_type_1 g k) = 0 := by
      rw [scaled_adjoint_embedding, show integer_series_to_laurent (0 : coordinate_index_type_1 g k) = 0 from rfl, period_lattice_vector_zero,
        smul_zero]
    simp [encard_bounded_polynomial_pairs_le, z]
  · obtain ⟨l, h₁, h₂⟩ := cover_map_eq_of_dvd (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := cover_map_eq_of_dvd (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_1 e s.1
    let τ : fixing_subgroup (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * extension_degree_bound g k) • Y.action τ (Y.cover.map (period_coordinate_vector_1 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := exists_period_coordinate_lift k₀ dvd z
    obtain ⟨l', hl'⟩ := exists_period_coordinate_lift k₀ dvd (h.local_data_add_nsmul (hl ▸ z))
    have act := h.action τ (16 * extension_degree_bound g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, prescribed_factors_of_cover_eq t hσ hl.symm,
      prescribed_factors_of_cover_eq t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [bounded_pairs_encard_symm h h']
    exact graded_pair_of_lattice_comparison v' dvd t' t h' h_loc_12718

end NumberFieldEmbeddings_1

end
