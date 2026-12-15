import P.ExistsBoundedCounterexampleCondition_M90731

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {D : IsHypersurfacePresentation} {p n : ℕ}
theorem action_iff_mul_action (α β : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (α * β) y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y) := by
  unfold integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem trace_one_ne_zero_of_finite_extension (y : complex_coordinate_condition D.n ℝ) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (1 : transform_compatible D.n ℚ) y = y := by
  unfold integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem hom_one_coeff : D.Hom D 1 := ⟨fun x => by simp, fun y h => show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials 1 y ∈ D.X by rwa [trace_one_ne_zero_of_finite_extension]⟩
theorem homogenize_mul_2 {α β : transform_compatible D.n ℚ} (a : D.Hom D α) (b : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y h => show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (α * β) y ∈ D.X by rw [action_iff_mul_action]; exact a.2 _ (b.2 y h)⟩
theorem orbit_approximation_even_scale : integral_matrix_polynomial_bound.WeightedPullbackData D D 1 1 := ⟨one_pos, hom_one_coeff, 1, hom_one_coeff, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem adjoint_equivariant {α : transform_compatible D.n ℚ} (a : D.Hom D α) (x z : complex_coordinate_condition D.n ℚ) : ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z = α *ᵥ ad D.L ℚ x *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, a.1]
theorem map_mem_of_generators_mem (β : transform_compatible D.n ℚ) {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ derivation_residue_set U) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y ∈ derivation_residue_set (U.map β.mulVecLin) := by
  refine (Submodule.span_le (p := (derivation_residue_set (U.map β.mulVecLin)).comap (β.map (Rat.cast : ℚ → ℝ)).mulVecLin)).2 ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, funext fun i => RingHom.map_mulVec (Rat.castHom ℝ) β x i⟩
variable {α β δ δ' : transform_compatible D.n ℚ} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ}
theorem root_coordinate_condition_2.map (h : root_coordinate_condition_2 D 𝔱 x) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    root_coordinate_condition_2 D (𝔱.map β.mulVecLin) (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β x) := by
  refine ⟨⟨b.2 x h.1.1, ?_, map_mem_of_generators_mem β h.1.2.2⟩, fun z => ⟨?_, fun k => ⟨α *ᵥ z, (h.2 _).2 fun a ha => ?_, ?_⟩⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact ⟨_, h.1.2.1 a ha a' ha', (adjoint_equivariant b a a').symm⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (adjoint_equivariant b a' a).trans (by rw [(h.2 a).1 ha a' ha', mulVec_zero])
  · have := adjoint_equivariant b a (α *ᵥ z)
    rw [mulVec_mulVec z β α, e, one_mulVec, show ad D.L ℚ (β *ᵥ a) *ᵥ z = 0 from k _ ⟨a, ha, rfl⟩] at this
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← e', ← mulVec_mulVec, ← this, mulVec_zero]
  · show β *ᵥ α *ᵥ z = z
    rw [mulVec_mulVec, e, one_mulVec]
theorem root_datum_compatible.map (h : root_datum_compatible D 𝔱 δ) (a : D.Hom D α) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    root_datum_compatible D (𝔱.map β.mulVecLin) (β * δ * α) := by
  refine ⟨homogenize_mul_2 (homogenize_mul_2 b h.1) a, ?_, ?_⟩
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul]
    exact h.2.1
  · rintro _ ⟨z, hz, rfl⟩
    show _ *ᵥ β *ᵥ z = β *ᵥ z
    rw [mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one, ← mulVec_mulVec, h.2.2 z hz]
theorem root_datum_compatible.mul (h : root_datum_compatible D 𝔱 δ) (h' : root_datum_compatible D 𝔱 δ') : root_datum_compatible D 𝔱 (δ * δ') := ⟨homogenize_mul_2 h.1 h'.1,
  det_mul δ δ' ▸ mul_ne_zero h.2.1 h'.2.1, fun a ha => by rw [← mulVec_mulVec, h'.2.2 a ha, h.2.2 a ha]⟩
theorem root_datum_compatible.pow (h : root_datum_compatible D 𝔱 δ) (k : ℕ) : root_datum_compatible D 𝔱 (δ ^ k) := by
  induction k with
  | zero => exact pow_zero δ ▸ ⟨hom_one_coeff, by simp, fun a _ => one_mulVec a⟩
  | succ k ih => exact pow_succ δ k ▸ ih.mul h
def exists_alg_equiv_of_fixed_values {R : Type} [Ring R] {a b : R} (e : b * a = 1) (e' : a * b = 1) : R →+* R where
  toFun z := b * z * a
  map_one' := by rw [mul_one, e]
  map_mul' z z' := by simp only [mul_assoc]; rw [← mul_assoc a b, e', one_mul]
  map_zero' := by simp
  map_add' z z' := by rw [mul_add, add_mul]
theorem is_integral_of_pow {R : Type} [Ring R] {z : R} {k : ℕ} (hk : 0 < k) (h : IsIntegral ℤ (z ^ k)) : IsIntegral ℤ z :=
  let ⟨f, m, e⟩ := h
  ⟨Polynomial.expand ℤ k f, m.expand hk, by rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact e⟩
theorem polynomial_ideal_point_set_condition.mul {N : ℕ} {γ : transform_compatible n ℚ} (h : polynomial_ideal_point_set_condition N γ) {k : ℕ} (hk : 0 < k) : polynomial_ideal_point_set_condition (k * N) γ := by
  obtain ⟨h0, h1, A, B, a, b⟩ := h
  have : ∀ A : transform_compatible n ℤ, pairing_condition_of_abs_det_le ((k : ℤ) • A) = (k : ℚ) • pairing_condition_of_abs_det_le A := fun A => Matrix.ext fun i j => by
    simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact ⟨Nat.mul_pos hk h0, h1, (k : ℤ) • A, (k : ℤ) • B, by rw [this, a, smul_smul, Nat.cast_mul],
    by rw [this, b, smul_smul, Nat.cast_mul]⟩
theorem exists_integral_prime_power_multiple (hp : p.Prime) {N E : ℕ} {γ : transform_compatible n ℚ} {A : transform_compatible n ℤ} (h0 : 0 < N) (a : pairing_condition_of_abs_det_le A = (N : ℚ) • γ) (hE : N ≤ p ^ E)
    (h : ∀ q : prime_matrix_type p, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p γ)) : ∃ B, pairing_condition_of_abs_det_le B = ((p ^ E : ℕ) : ℚ) • γ := by
  have : ∀ i j, ∃ k, p ^ E = (γ i j).den * k := fun i j => by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (γ i j).den_ne_zero fun {l} hl e => by_contra fun e' =>
      not_dvd_den_of_padic_norm_le_one (h ⟨⟨l, hl⟩, e'⟩ i j) e
    have h2 : γ i j = Rat.divInt (A i j) N := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
      exact (congrFun (congrFun a i) j).symm
    have h3 : (γ i j).den ≤ N := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))
    rw [h1] at h3 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans hE))
  choose k hk using this
  refine ⟨.of fun i j => (γ i j).num * k i j, Matrix.ext fun i j => ?_⟩
  simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast,
    ← Rat.mul_den_eq_num]
  rw [hk i j, Nat.cast_mul]
  ring
theorem inverse_contraction_eq_right_inverse {γ : transform_compatible n ℚ} (h : γ.det ≠ 0) {a : transform_compatible n (EventuallyRingHom p)} (e : skew_adjoint_of_hermitian_contraction p γ * a = 1) : skew_adjoint_of_hermitian_contraction p γ⁻¹ = a := by
  rw [← Matrix.mul_one (skew_adjoint_of_hermitian_contraction p γ⁻¹), ← e, ← Matrix.mul_assoc, ← local_matrix_map_mul, nonsing_inv_mul _ (Ne.isUnit h), endpoint_order_one, Matrix.one_mul]

theorem graded_family_frobenius_estimate {C : D.LevelIndexedCoordinateFamily} {v : Pad_200 p} [Fact p.Prime] {r₀ c F E N₀ d₀ : ℕ} {y : complex_coordinate_condition D.n ℝ} {u : ℕ → transform_compatible D.n ℤ} {w : ℕ → matrix_transformation_group D.n}
    {γ γ' a w' : transform_compatible D.n (EventuallyRingHom p)} {δ₀ : transform_compatible D.n ℚ} (hr : Ari_100 p (3 * r₀)) (hu : TwoPointTestFunction u γ) (hw : TwoPointTestFunction (fun M => (w M).1) w')
    (e : γ * γ' = 1) (hγ : ∀ q, CartierOperator q 1 γ') (e₁ : a * w' = 1) (ha : ∀ q, CartierOperator q 1 a) (m : root_coordinate_condition_2 D 𝔱 x)
    (ta : ∀ z ∈ 𝔱, γ *ᵥ w' *ᵥ isa_101 p z = w' *ᵥ isa_101 p z) (i₀ : root_datum_compatible D 𝔱 δ₀) (n₀ : polynomial_ideal_point_set_condition N₀ δ₀) (fx : ∀ z, δ₀ *ᵥ z = z ↔ z ∈ 𝔱)
    (sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱)
    (den : ∀ δ (N : ℕ), root_datum_compatible D 𝔱 δ → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → ∃ d ≤ d₀, polynomial_ideal_point_set_condition (d * N) δ)
    (i : root_datum_compatible D 𝔱 δ) (int : IsIntegral ℤ ((p : ℚ) ^ c • δ)) (hF : 0 < F) (upper_half_plane_twist : w' * skew_adjoint_of_hermitian_contraction p (δ ^ F) = γ ^ (c * F) * w')
    (spe_100 : ∀ q : prime_matrix_type p, q.1.1 ∣ 3 * r₀ → (w' * skew_adjoint_of_hermitian_contraction p δ).map (· q) = (γ ^ c * w').map (· q))
    (st : ∀ M, Ari_100 p M → w M ∈ D.norm_kronecker_eq_mul 3 ∧ multivariate_polynomial_analytic_hypothesis.SiegelGeneratorStep C v E M y (arithmeticAction_1 (w M) x) ∧ multivariate_polynomial_analytic_hypothesis.SiegelGeneratorStep C v E M (arithmeticAction_1 (w M) x) y)
    (b₁ : N₀ ≤ E) (b₂ : d₀ * p ^ c ≤ E) (b₃ : d₀ + (c + 1) * F ≤ E) : MatrixReduction.ProjectiveBoxChart C v r₀ y u c E F x w 𝔱 δ₀ δ := by
  have hp : p.Prime := Fact.out
  have e₂ : w' * a = 1 := mul_eq_one_comm.1 e₁
  have key : ∀ M (k : ℕ) (z : transform_compatible D.n ℚ) (q : prime_matrix_type p), Ari_100 p M → (w' * skew_adjoint_of_hermitian_contraction p z).map (· q) = (γ ^ k * w').map (· q) →
      CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p z) ∧ CartierOperator q ‖(M : ℚ_[q.1.1])‖ (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (w M).1 * z) - skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (u M ^ k * (w M).1))) := fun M k z q l h => by
    have h0 : CartierOperator q ‖(M : ℚ_[q.1.1])‖ (w' * skew_adjoint_of_hermitian_contraction p z - γ ^ k * w') := fun i j => by
      exact (norm_eq_zero.2 (sub_eq_zero.2 (congrFun (congrFun h i) j))).trans_le (norm_nonneg _)
    have h1 : CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p z) := by
      rw [← Matrix.one_mul (skew_adjoint_of_hermitian_contraction p z), ← e₁, Matrix.mul_assoc]
      exact (ha q).definable_matrix_mul_eq_one (h0.cartier_of_sub (padic_inv_norm_le_of_dvd q M) ((hu.int.pow k).definable_matrix_mul_eq_one hw.int))
    have h2 := valuation_condition_iff_cartier_1.1 (hw M l.1 l.2.2) q
    refine ⟨h1, ?_⟩
    rw [coordinate_map_mul_vec, matrix_embedding_pow, local_matrix_map_mul, local_matrix_map_mul, padic_map_pow]
    exact ((h2.coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (cartier_operator_of_integer_matrix _) h1).trans h0).trans
      (((valuation_condition_iff_cartier_1.1 (hu M l.1 l.2.2) q).cartier_operator_pow_sub_pow (norm_nonneg _) (cartier_operator_of_integer_matrix _) hu.int k).coeff_mul_sub_extremes_mem h2 (norm_nonneg _)
        ((cartier_operator_of_integer_matrix _).pow k) hw.int).symm
  refine ⟨⟨m.1, m.2, fun z => (fx z).symm⟩, ⟨i₀.1, N₀, b₁, n₀⟩, sep, fun M l => ⟨(st M l).1, fun M' l' d => ?_⟩,
    ⟨hF, by nlinarith, i.1, i.2.2, ?_, ?_, int, fun M l => eqv_of_affine_relation l.1 (valuation_condition_iff_cartier_1.2 fun q => (key M _ _ q l (by rw [upper_half_plane_twist])).2)⟩,
    fun j => ?_, fun M l => (st M l).2, fun M l z hz k => ?_⟩
  · exact germ_bound_of_coordinate_lifts l.1 l.2.2 (valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 (hw M l.1 l.2.2) q).trans
      ((valuation_condition_iff_cartier_1.1 (hw M' l'.1 l'.2.2) q).mono (padic_norm_le_of_dvd q d)).symm)
  · obtain ⟨d, h1, h2⟩ := den δ (p ^ c) i (pow_pos hp.pos c) (by exact_mod_cast int)
    exact ⟨_, (Nat.mul_le_mul_right _ h1).trans b₂, h2⟩
  · obtain ⟨d, h1, h2, h3, A, B, hA, hB⟩ := den (δ ^ F) (p ^ (c * F)) (i.pow F) (pow_pos hp.pos _)
      (by rw [Nat.cast_pow, pow_mul, ← smul_pow]; exact int.pow F)
    have h4 : d * p ^ (c * F) ≤ p ^ E := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by nlinarith))
    obtain ⟨A', hA'⟩ := exists_integral_prime_power_multiple hp h2 hA h4 fun q => (key _ _ _ q hr (by rw [upper_half_plane_twist])).1
    obtain ⟨B', hB'⟩ := exists_integral_prime_power_multiple hp h2 hB h4 fun q => by
      rw [inverse_contraction_eq_right_inverse h3 (a := a * γ' ^ (c * F) * w') (mul_eq_one_comm.1 (by
        rw [Matrix.mul_assoc, upper_half_plane_twist, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ w',
          ← (show Commute γ' γ from (mul_eq_one_comm.1 e).trans e.symm).mul_pow, mul_eq_one_comm.1 e, one_pow,
          Matrix.one_mul, e₁]))]
      exact ((ha q).definable_matrix_mul_eq_one ((hγ q).pow _)).definable_matrix_mul_eq_one hw.int
    exact ⟨pow_pos hp.pos E, h3, A', B', hA', hB'⟩
  · have l : Ari_100 p ((3 * r₀) ^ (j + 1)) := ⟨pow_pos hr.1 _, hr.2.1.trans (dvd_pow_self _ j.succ_ne_zero), hr.2.2.pow_left _⟩
    obtain ⟨d, A, -, h1, h2⟩ := exists_local_integral_of_valuation_mem {q : prime_matrix_type p | q.1.1 ∣ 3 * r₀} l.1 fun q hq => skew_adjoint_sub _ _ ▸ (key _ c δ q l (spe_100 q hq)).2
    refine ⟨d, A, Nat.coprime_of_dvd fun k hk h3 h4 => h1 ⟨⟨k, hk⟩, fun h5 => ?_⟩ h4 h3, h2⟩
    exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2.2 h4 (dvd_of_eq h5))
  · let Z : transform_compatible D.n ℤ := .of fun i _ => z i
    have h1 : γ * (w' * skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le Z)) = w' * skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le Z) := Matrix.ext fun i _ => congrFun (ta _ hz) i
    refine germ_bound_of_coordinate_lifts (A := u M * ((w M).1 * Z)) (B := (w M).1 * Z) l.1 l.2.2 (valuation_condition_iff_cartier_1.2 fun q => ?_) k k
    have h2 := (valuation_condition_iff_cartier_1.1 (hw M l.1 l.2.2) q).coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (cartier_operator_of_integer_matrix _) (cartier_operator_of_integer_matrix Z)
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, local_matrix_map_mul, local_matrix_map_mul]
    exact ((valuation_condition_iff_cartier_1.1 (hu M l.1 l.2.2) q).coeff_mul_sub_extremes_mem h2 (norm_nonneg _) (cartier_operator_of_integer_matrix _) (hw.int.definable_matrix_mul_eq_one (cartier_operator_of_integer_matrix Z))).trans (h1.symm ▸ h2.symm)

end finite_scale_index.RankedValueSpace
