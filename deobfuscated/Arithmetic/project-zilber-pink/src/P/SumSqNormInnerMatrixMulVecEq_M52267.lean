import P.ExistsAnalyticInverseAdd_M72294

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition exists_monic_division_degree_bound)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p n : ℕ}
theorem matrix_lift_mul_2 (α β : transform_compatible n ℚ) : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (α * β) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem transform_single_one : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rational_matrix_lift_nat_smul (k : ℕ) (α : transform_compatible n ℚ) : skew_adjoint_of_hermitian_contraction p ((k : ℚ) • α) = (k : EventuallyRingHom p) • skew_adjoint_of_hermitian_contraction p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (exists_ring_realization_of_stabilizer p).mapMatrix k α
theorem valuation_condition_iff_cartier {a : transform_compatible n (EventuallyRingHom p)} : matrix_congruent_at_level 1 a 0 ↔ ∀ q, CartierOperator q 1 a := by simp [valuation_condition_iff_cartier_1]
theorem generator_intertwines_ad (t : complex_coordinate_condition D.n ℚ) : ad D.L (EventuallyRingHom p) (isa_101 p t) = skew_adjoint_of_hermitian_contraction p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, isa_101, skew_adjoint_of_hermitian_contraction, Matrix.sum_apply]
theorem commute_of_mem_adjoin_1 {t : complex_coordinate_condition D.n ℚ} {θ : transform_compatible D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : transform_compatible D.n (EventuallyRingHom p)} (a : Lie.ProductFieldAutomorphism D.L g)
    (f : g *ᵥ isa_101 p t = isa_101 p t) : g * skew_adjoint_of_hermitian_contraction p θ = skew_adjoint_of_hermitian_contraction p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← generator_intertwines_ad, a.2, f]
  | algebraMap r =>
    rw [show skew_adjoint_of_hermitian_contraction p (algebraMap ℚ (transform_compatible D.n ℚ) r) = scalar _ (exists_ring_realization_of_stabilizer p r) from diagonal_map (map_zero (exists_ring_realization_of_stabilizer p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show skew_adjoint_of_hermitian_contraction p (x + y) = skew_adjoint_of_hermitian_contraction p x + skew_adjoint_of_hermitian_contraction p y from map_add (exists_ring_realization_of_stabilizer p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [local_matrix_map_mul, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem fixes_residue_of_fixes_generators {U : RootCorootAxioms D.n} {θ : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ derivation_residue_set U) (h : ∀ a ∈ U, θ *ᵥ a = a) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem ad_mul_vec_antisymm {a b : complex_coordinate_condition D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem adic_completion_congr (hp : p.Prime) (h3 : 3 < p) {u : ℕ → transform_compatible n ℤ} {γ : transform_compatible n (EventuallyRingHom p)} (hu : TwoPointTestFunction u γ) {t : complex_coordinate_condition n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) := by
  let Z : transform_compatible n ℤ := .of fun i _ => t i
  have : γ * skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le Z) = skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le Z) := eq_of_all_level_congruences hp h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => by
    refine ((valuation_condition_iff_cartier_1.1 (hu M l.1 l.2.2) q).coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (cartier_operator_of_integer_matrix _) (cartier_operator_of_integer_matrix Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine local_matrix_map_mul _ _ ▸ coordinate_map_mul_vec _ _ ▸ valuation_condition_iff_cartier_1.1 (matrix_congruent_of_equiv hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [pairing_condition_of_abs_det_le, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem exists_integral_matrix_lift {α : transform_compatible n ℚ} {A : transform_compatible n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α)
    (h : ∀ q : prime_matrix_type p, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) : ∃ B, pairing_condition_of_abs_det_le B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => not_dvd_den_of_padic_norm_le_one (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem matrix_cast_smul (k : ℕ) (A : transform_compatible n ℤ) : pairing_condition_of_abs_det_le ((k : ℤ) • A) = (k : ℚ) • pairing_condition_of_abs_det_le A := Matrix.ext fun i j => by
  simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem polynomial_ideal_point_set_condition.det_mul_balance_invariant {N N' : ℕ} {α β : transform_compatible n ℚ} (h : polynomial_ideal_point_set_condition N α) (h' : polynomial_ideal_point_set_condition N' β) : polynomial_ideal_point_set_condition (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨exi_122, evr_100, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 exi_122, det_mul α β ▸ mul_ne_zero a1 evr_100, A * A', B' * B,
    by rw [coordinate_map_mul_vec, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [coordinate_map_mul_vec, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem polynomial_ideal_point_set_condition.exi_104 {N : ℕ} {α β : transform_compatible n ℚ} (h : polynomial_ideal_point_set_condition N α) (e : β * α = 1) : polynomial_ideal_point_set_condition N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem matrix_level_condition.pow {N : ℕ} {η : transform_compatible n (EventuallyRingHom p)} (h : matrix_level_condition N η) (m : ℕ) : matrix_level_condition (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, valuation_condition_iff_cartier.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (valuation_condition_iff_cartier.1 h.2.2.1 q).pow m,
    valuation_condition_iff_cartier.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (valuation_condition_iff_cartier.1 h.2.2.2 q).pow m⟩
theorem exists_coprime_multiplier {d N : ℕ} {δ : transform_compatible D.n ℚ} (h : integral_matrix_polynomial_bound.WeightedPullbackData D D d δ) (h' : polynomial_ideal_point_set_condition N δ) : integral_matrix_polynomial_bound.WeightedPullbackData D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : transform_compatible n (EventuallyRingHom p)} {δ : transform_compatible n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, CartierOperator q 1 a ∧ CartierOperator q 1 a') (hd : d.Coprime p)
  (exi_145 : polynomial_ideal_point_set_condition d δ) (h : skew_adjoint_of_hermitian_contraction p δ * a = a * η)
include e h in
theorem adjoint_eq_subspace_image : skew_adjoint_of_hermitian_contraction p δ = exists_alg_equiv_of_fixed_values e (mul_eq_one_comm.1 e) η := by
  rw [show exists_alg_equiv_of_fixed_values e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd exi_145 h
theorem ideal_point_of_divisibility (hη : matrix_level_condition N η) : polynomial_ideal_point_set_condition N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := exi_145
  have k : ∀ {α : transform_compatible n ℚ} {A z}, pairing_condition_of_abs_det_le A = (d : ℚ) • α → skew_adjoint_of_hermitian_contraction p α = a * z * a' → matrix_congruent_at_level 1 ((N : EventuallyRingHom p) • z) 0 →
      ∃ B, pairing_condition_of_abs_det_le B = (N : ℚ) • α := fun hA e' c => exists_integral_matrix_lift hd h0 (by rw [matrix_cast_smul, hA, smul_comm]) fun q => by
    rw [rational_matrix_lift_nat_smul, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.definable_matrix_mul_eq_one (valuation_condition_iff_cartier.1 c q)).definable_matrix_mul_eq_one (ha q).2
  obtain ⟨A', hA'⟩ := k hA (adjoint_eq_subspace_image e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (inverse_contraction_eq_right_inverse h1 (by
    rw [adjoint_eq_subspace_image e h]
    exact (map_mul (exists_alg_equiv_of_fixed_values e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem integral_of_prime_tests (hη : local_matrix_level_condition N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := exi_145
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : transform_compatible n ℤ →ₗ[ℤ] transform_compatible n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := exists_integral_matrix_lift (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [matrix_cast_smul, matrix_embedding_pow, matrix_cast_smul, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [rational_matrix_lift_nat_smul, padic_map_pow, rational_matrix_lift_nat_smul, adjoint_eq_subspace_image e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (EventuallyRingHom p), ← Nat.cast_smul_eq_nsmul (EventuallyRingHom p)]
      exact ((ha q).1.definable_matrix_mul_eq_one (valuation_condition_iff_cartier.1 (h2 k) q)).definable_matrix_mul_eq_one (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • pairing_condition_of_abs_det_le B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd exi_145 in
theorem local_minpoly_degree_le (q : prime_matrix_type p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : transform_compatible n ℚ →+* transform_compatible n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((exists_alg_equiv_of_fixed_values (mul_eq_one_comm.1 e) e).comp (exists_ring_realization_of_stabilizer p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * skew_adjoint_of_hermitian_contraction p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem local_matrix_level_condition.pow {N : ℕ} {η : transform_compatible n (EventuallyRingHom p)} (h : local_matrix_level_condition N η) (m : ℕ) : local_matrix_level_condition (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
theorem CompatibleValuationFamily.valuation_comparison_of_linear_forms {P : WittCoordinateLift e} {y a E} (h : CompatibleValuationFamily P ⟨y, a, E⟩) (E' : OrthogonalTripotentDecomposition e) : CompatibleValuationFamily P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, spe_100, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← matrix_lift_mul_2, spe_100, transform_single_one, Matrix.mul_one]⟩, a2⟩
theorem coordinate_factor_identity {Z : WittCoordinateLift e} {η j} {𝔱 : RootCorootAxioms D.n} (h : Eq (Z.exists_congruent_factor η) (Z.exists_fraction_of_adjoin_eq j)) (z : Z.a * Z.a⁻¹ = 1) (ta : root_coroot_compatibility_3 Z.a 𝔱 η) :
    ∃ β, root_datum_compatible D 𝔱 β ∧ skew_adjoint_of_hermitian_contraction p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have spe_100 : skew_adjoint_of_hermitian_contraction p β * Z.a = Z.a * η := (congrArg (skew_adjoint_of_hermitian_contraction p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← local_matrix_map_mul, e1, endpoint_order_one, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => rational_coordinate_embedding_injective (p := p) ?_⟩, spe_100⟩
  have := ta x hx
  rwa [← spe_100, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, padic_cast_mul_vec] at this
omit [Fact p.Prime] in
theorem orbit_data_top {e : Loc p} {Λ ϱ} (h : e.Gal_100 Λ ϱ) : e.Gal_100 ⊤ ϱ :=
  ⟨growth_subalgebra_mono_1 le_top le_rfl h.1, h.2.1, fun τ a => ⟨growth_subalgebra_mono_1 le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.reindex_bounded_family (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.o153732 {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.reindex_bounded_family b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.sum_sq_norm_inner_matrix_mul_vec_eq {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.nonarchimedean_sum_le_one_mul {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.valuation_eq_uniformizer_pow_2 {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem log_pow_mono (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end finite_scale_index.RankedValueSpace
