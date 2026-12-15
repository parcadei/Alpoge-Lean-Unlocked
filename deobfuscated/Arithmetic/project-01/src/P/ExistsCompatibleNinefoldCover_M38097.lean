import P.NormalizedCoeffAutomorphism_M27027
import P.NumberFieldExtensionConditionHolds_M32347
import P.TrdegOfIndependentCoordinatePolynomial_M72208
import P.ExPowEqImaginaryUnit_M71083
import P.GroupConditionOfCoprime_M14614

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem Com_100.Isc_100.exists_compatible_ninefold_cover {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _} (cover : F.Isc_100 X) :
    ∃ Y : SeparatingFormFamily g (k * 9) _ _, F.Isc_100 Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← nsmul_inv_cast_smul (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.exi_130, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • exists_kernel_vector_or_bounded_multiplier l = _
    rw [smul_comm, mul_smul, nsmul_inv_cast_smul (by decide)]
  · obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    change N.mulVec (eve_101 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (eve_101 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open is_dependent_over_set PlaneCurveParametrizationData finite_place_sum in
theorem padic_coefficient_condition.padic_coefficient_comparison {M : int_106.Equ_100} {ε C Γ} [AddCommGroup C] {X : SeparatingFormFamily g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p} {a₀} (h : padic_coefficient_condition ι Y.θ a₀) (t : p ≠ 3) (h_mem_2487 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • exists_kernel_vector_or_bounded_multiplier l) {σ : Γ} {γ : RingAut Alg_100} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : padic_automorphism_condition ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : auxiliary_index_type (Fin g)}
    (ha : X.map (n ^ 2 • chain_of_injective_reindexing a) = 0) (move : X.action σ (X.map (chain_of_injective_reindexing a)) = X.map (chain_of_injective_reindexing a')) (b : FiniteRelationWitnesses (Fin g) 9) :
    ‖ι (exists_homogeneous_polynomial_over_algebra 9 ε Y.θ ((16 * n) • a) b - 1 * exists_homogeneous_polynomial_over_algebra 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (exists_nonzero_quadratic_slice Y.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have one := K.theta_character_norm_eq_one (ε := ι) (K.period_matrix_intertwining_2 Y.dyadic_quadratic_valuation_bound)
  have eigenvector_eq_zero (m : ℕ) (x : auxiliary_index_type (Fin g)) : chain_of_injective_reindexing (m • x) = m • chain_of_injective_reindexing x := map_nsmul (AddMonoidHom.mk' chain_of_injective_reindexing reindex_add_1) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : FiniteRelationWitnesses (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : field_range_le_of_ratios_generate b' = field_range_le_of_ratios_generate b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [field_range_le_of_ratios_generate, b'] <;> push_cast <;> field_simp
  have tb : X.base_estimate_of_norm_transform b' = trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) (EvenAutomorphicFunctionConditions X.Ω) := by
    rw [show chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b by ext <;> simp [field_range_le_of_ratios_generate, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, AdjointGeneratingTriple.integral_generator_mod_prime, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding]
    push_cast
    ring
  obtain ⟨κ, exists_rational_intertwiner_of_weight_vanishing⟩ : ∃ κ, ∀ x, κ * EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← h_mem_2487, Y.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) x) * (Y.θ (x + exists_coordinate_slice_degree_lt_three b) / Y.θ a₀)
  have v₁ (x) : κ * X.base_estimate_of_norm_transform b' (chain_of_injective_reindexing x) = e (v x) := by
    rw [tb, trdeg_of_independent_coordinate_polynomials, mul_left_comm, ← reindex_add_1, exists_rational_intertwiner_of_weight_vanishing, substitution_reindex, map_mul, Y.dyadic_quadratic_valuation_bound.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + exists_coordinate_slice_degree_lt_three b))
  obtain ⟨G, hG, law⟩ := X.matrix_pair_compatibility_of_transform σ b'
  have value (m : ℕ) (x x' : auxiliary_index_type (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • chain_of_injective_reindexing x) = 0)
      (u : X.action σ (X.map (chain_of_injective_reindexing x)) = X.map (chain_of_injective_reindexing x')) : (σ.1 κ • G + -κ • X.base_estimate_of_norm_transform b') (chain_of_injective_reindexing ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, eigenvector_eq_zero _ x, law m _ _ m₀ hx u, ← eigenvector_eq_zero]
    simp [sub_eq_add_neg]
  have add (x y : Alg_100) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := padic_norm_nat_eq_one (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.LatticeThetaFunction (σ.1 κ • G + -κ • X.base_estimate_of_norm_transform b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.base_estimate_is_theta_function b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.weighted_frame_of_homogeneous_eval.even_weight_frame_estimate (P := P) (κ := κ) X.exi_130 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.dyadic_quadratic_valuation_bound.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat hx
      exact ⟨_, le x, (exists_rational_intertwiner_of_weight_vanishing x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [torsion_card_le_degree_pow, ← hl, eigenvector_eq_zero, smul_comm, nsmul_inv_cast_smul (by decide), ← reindex_add_1, exists_rational_intertwiner_of_weight_vanishing, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat (x := (k * 9) • torsion_card_le_degree_pow ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, torsion_card_le_degree_pow, smul_inv_smul₀ (by positivity), AdjointGeneratingTriple.period_pair_smul_1, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • chain_of_injective_reindexing x) = 0 := by
        rw [hx, smul_comm, torsion_card_le_degree_pow, nsmul_inv_cast_smul (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [eigenvector_eq_zero, hx, torsion_card_le_degree_pow, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := chain_of_injective_reindexing ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← eigenvector_eq_zero, (IntegralPolynomials_4.mem_adjoint_representation_iff.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (SeparatingFormFamily.map_nsmul_zero_of_dvd ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [exists_homogeneous_polynomial_over_algebra, mul_div_assoc] using this

open is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap DualLieFrames.T in
theorem Com_100.Isc_100.padic_action_on_torsion {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _} (cover : F.Isc_100 X) {p : ℕ}
    [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ (j : ℕ) (P : TranslatedThresholdFamily A), 3 ^ j • P = 0 → γ • P = P) {γ : compatible_group_actions K}
    (f : padic_automorphism_condition ι 1 γ.1) {N : ℕ} {P : TranslatedThresholdFamily A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.exists_compatible_ninefold_cover
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, h_mem_2487, hπ⟩ := exists_torsion_uniformization_of_periods (A := commuting_span_involution_bound A) (j := X.map) ⟨F.dim_eq, X.exi_130, ⟨fun a z => mem_lattice_iff_exists_embedding.2
    (X.integral a z), _, X.ne_zero, fun l hl => (mem_lattice_iff_exists_embedding.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := exists_bounded_principal_multiple (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_annihilators_force_zero ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.exists_independent_descent τ (int_106.exists_residue_specialization b.le τ) rfl (m • a) (m • a) (h (int_106.exists_residue_specialization b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := specialization_comparison e γ.1
  let s : Eff_100.bou_100 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.wit_101 (σ := s) hσ
  have inj : Function.Injective (WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl) := PairedCoreHypotheses.point_map_injective (commuting_span_involution_bound A) e rfl
  refine torsion_difference_annihilated (A := commuting_span_involution_bound A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (is_dependent_over_set.encard_ge_of_short_vector K (commuting_span_involution_bound A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : int_106.compatible_group_actions K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.exists_theta_mem_mul_with_smul_identity _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.exists_theta_mem_mul_with_smul_identity Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.difference_mem_of_theta_approx t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.padic_coefficient_comparison t h_mem_2487 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := PairedCoreHypotheses.exists_lift_of_torsion (A := commuting_span_involution_bound A) (PairedCoreHypotheses.field_condition_of_nat_condition encard_ge_of_short_vector) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((PairedCoreHypotheses.WittCoordinateLift.map (commuting_span_involution_bound A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end NumberFieldEmbeddings_1
