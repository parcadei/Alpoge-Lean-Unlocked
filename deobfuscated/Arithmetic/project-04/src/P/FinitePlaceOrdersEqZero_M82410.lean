module
public import P.ExistsCyclicGeneratorOfNonCm_M19372
public import P.ExistsLatticeHomothety_M13299
public import P.FrameDetNeZero_M22491
public import P.ValuationOneSubRootOfUnity_M93279
public import P.ExistsPeriodRatioNormLtOne_M06967
public import P.InertiaIterateJOrderBound_M73777
public import P.ValuationLeOneOfOrderNonneg_M02975
public import P.EmbeddingEqOfHomotheticLattices_M12827

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem finite_place_order_nat_nonneg (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ finite_place_order w (n : L) := by
  unfold finite_place_order
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem finite_place_orders_eq_zero (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : finite_place_order w ((x * y : ℕ) : L) = 0 ↔ finite_place_order w (x : L) = 0 ∧ finite_place_order w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : finite_place_order w ((x * y : ℕ) : L) = finite_place_order w (x : L) + finite_place_order w (y : L) := by
    unfold finite_place_order
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := finite_place_order_nat_nonneg w x
  have := finite_place_order_nat_nonneg w y
  omega

omit [Fact p.Prime] in
private theorem finite_place_orders_eq_zero_1 (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : finite_place_order w ((6 * p * m : ℕ) : L) = 0) :
    finite_place_order w (6 * p : L) = 0 ∧ finite_place_order w (p : L) = 0 ∧ finite_place_order w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (finite_place_orders_eq_zero w (by positivity) hm).1 h
  have h₃ := ((finite_place_orders_eq_zero w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem coprime_prime_of_pos_lt {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem prescribed_local_factors_one (τ : ℍ) : PrescribedLocalFactors 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem frame_local_factors_under_inertia (f : Frame W p L) (h_arg_12296 : IntermediateField.adjoin ℚ {jInv_1 W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_le_5730 : PrescribedLocalFactors X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (h_arg_5922 : finite_place_order w (6 * p : L) = 0)
    (h_loc_11716 : 0 ≤ finite_place_order w (a (jInv_1 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (wed_100 : (v : ZMod p) ≠ 0) (h_loc_4643 : (v : ZMod p) * k = u)
    (hw : finite_place_order w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact wed_100 (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := exists_scaled_period_representatives h_le_5730 hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := exists_scaled_period_representatives (prescribed_local_factors_one (f.τ a)) hv₀ p
  have hμ₁ : matrix_factor 1 (f.τ a) = 1 := by simp [matrix_factor]
  have is_unit_of_matrix_base_change : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [is_unit_of_matrix_base_change, one_mulVec] at hW₂
  have h_loc_24510 : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, h_loc_4643]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine period_comparison_of_integral_invariant f.ι w (f.τ a) (a (jInv_1 W)) (f.invariant a) h_loc_11716 hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.map_torsion_coordinate_2, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.map_torsion_coordinate_2, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := inertia_iterate_j_order_bound f w h_arg_5922 s a h_loc_11716 hs k' (smul_ne_zero wed_100 hv')
      rwa [hsab, h_loc_24510] at h
  have hμ := matrix_factor_ne_zero h_le_5730
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine embedding_eq_of_homothetic_lattices f h_arg_12296 a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * matrix_factor X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * matrix_factor X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * matrix_factor X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem exists_matrix_of_prescribed_factors (f : Frame W p L) (h_arg_12296 : IntermediateField.adjoin ℚ {jInv_1 W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_le_5730 : PrescribedLocalFactors X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      finite_place_order w (6 * p * M : L) = 0 → 0 ≤ finite_place_order w (a (jInv_1 W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ is_scalar_matrix ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := h_le_5730.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have h_loc_6356 : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), finite_place_order w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → is_scalar_matrix (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have dif_105 := frame_det_eq_one_of_inertia f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, h_loc_6356, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have h_mem_2526 : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, h_mem_2526, ?_⟩
    rw [h_mem_2526, Matrix.det_smul, Fintype.card_fin, h_loc_6356] at dif_105
    exact dif_105
  set N := X₀.det.natAbs with hN
  have h_loc_25007 : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have h_lt_359 : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [h_loc_25007]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, height_cons_one_le_sum, hu2, polynomial_span_condition_holds, h_loc_4643⟩ := exists_period_ratio_norm_lt_one k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd height_cons_one_le_sum h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have h_ne_zero_120 : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at h_loc_4643
      exact mul_ne_zero hvp h_ne_zero_120 h_loc_4643
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have h_ne_zero_1096 : 0 < V := Int.natAbs_pos.2 height_cons_one_le_sum.ne'
    have double_le_scaled_pow : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact polynomial_span_condition_holds
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw h_loc_11716 hs hsab aev_102
    have hw' : finite_place_order w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨h_arg_5922, hwp, h_mem_1975⟩ := finite_place_orders_eq_zero_1 w hp₀ (by positivity) hw'
    have h_loc_20602 := ((finite_place_orders_eq_zero w hN₀.ne' (by positivity)).1 h_mem_1975).2
    obtain ⟨k, h_mem_2526, valuation_condition_of_analytic_hypotheses⟩ := key w s hwp hs aev_102
    have h_le_515 : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (valuation_condition_of_analytic_hypotheses.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' h_loc_7586
      refine hab (frame_local_factors_under_inertia f h_arg_12296 a b h_le_5730 w s h_arg_5922 h_loc_11716 hs hsab h_mem_2526
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp h_loc_7586 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (finite_place_orders_eq_zero w (by positivity) (by positivity)).2 ⟨hw', h_loc_20602⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ double_le_scaled_pow
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have h_loc_13578 : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (coprime_prime_of_pos_lt hU₀ hUp)).mul_right
          (coprime_prime_of_pos_lt hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (coprime_prime_of_pos_lt h_ne_zero_1096 h_loc_13578))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 h_le_515 with rfl | rfl
    · exact core u rfl h_loc_4643
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, h_loc_4643, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw h_loc_11716 hs hsab aev_102
    have hw' : finite_place_order w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := finite_place_orders_eq_zero_1 w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, valuation_condition_of_analytic_hypotheses⟩ := key w s hwp hs aev_102
    exact hk₀ ⟨k, valuation_condition_of_analytic_hypotheses⟩

end Corollaries_1.SubspaceDegree
