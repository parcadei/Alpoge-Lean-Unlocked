import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.SubAddMemLatticeOfWeierstrassEq_M08777

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

open WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

theorem period_point_uniformization (l : ℂ) (L : PeriodPair) (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) :
    (∀ a b : ℂ, period_point L l (a + b) = period_point L l a + period_point L l b) ∧
      (∀ z : ℂ, period_point L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (period_point L l) :=
  residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L h

theorem period_point_int_mul (l : ℂ) (L : PeriodPair) (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (k : ℤ)
    (z : ℂ) : period_point L l ((k : ℂ) * z) = k • period_point L l z := by
  have := map_zsmul (residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.marked_curve_uniformization l L (period_point_uniformization l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem mul_mem_lattice_iff_smul_eq_zero (l : ℂ) (L : PeriodPair) (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (n : ℕ)
    (z : ℂ) : period_point L l ((n : ℂ) * z) = n • period_point L l z := by
  have := period_point_int_mul l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem period_point_compatibility {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) h) (period_point L m z) = period_point L l z := by
  subst h
  rfl

theorem period_point_transport (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) (w'' : ℂ) (hP : map_of_real_mul σ l P = period_point L (σ l) w'') :
    marked_affine_point_map σ l h P = period_point L l w'' := by
  unfold marked_affine_point_map
  rw [hP]
  exact period_point_compatibility h L w''

theorem exists_pos_nat_mul_mem_lattice (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem exists_nat_mul_mem_lattice (L : PeriodPair) (β : ℂ) (h_ne_zero_1056 : β ≠ 0)
    (h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_loc_21710 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (h_loc_21710 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.first_period_ne_zero_3 L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have par_101 : β * (β * w) ∈ L.lattice := h_loc_21710 _ hw
    have := sub_mem hm1 par_101
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases form_nonneg_of_mem : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [form_nonneg_of_mem] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e h_ne_zero_1056
      · exact sub_eq_zero.mp e
    refine exists_pos_nat_mul_mem_lattice L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply h_ne_zero_1056
    rw [hb, h0]
    simp
  · exact exists_pos_nat_mul_mem_lattice L w _ form_nonneg_of_mem hn

def scale_period_pair (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem mem_scaled_lattice_iff_inv_mul_mem_1 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (scale_period_pair L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [scale_period_pair]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [scale_period_pair]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem lattice_cubic_identity (l : ℂ) (L : PeriodPair) (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) :
    L.g₂ = 4 * (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l ^ 3 / 27 - L.g₂ * residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 12) := by
  have e := residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_curve_eq_marked_curve L l h
  have finite_prime_condition_of_max_valuation_diff := congrArg WeierstrassCurve.a₄ e
  have eval_zero_combination_eq_sq := congrArg WeierstrassCurve.a₆ e
  simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, residue_matrix_condition_6.MarkedLabel] at finite_prime_condition_of_max_valuation_diff eval_zero_combination_eq_sq
  constructor
  · linear_combination (-4) * finite_prime_condition_of_max_valuation_diff
  · linear_combination (-4) * eval_zero_combination_eq_sq

theorem fixes_weierstrass_invariants (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := lattice_cubic_identity l L h
  have ha : σ (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.exists_adjoin_generator_smul_sq l := by
    simp [residue_matrix_condition_6.exists_adjoin_generator_smul_sq, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem value_eq_of_range_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_sequence_eq_of_lattice_eq L L' h 4, residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_sequence_eq_of_lattice_eq L L' h 6]
  exact ⟨rfl, rfl⟩

theorem integrality_of_weierstrass_condition (hG : weierstrass_arithmetic_condition_31) : period_point_stability_of_lattice_relation := by
  intro F l β hl h_ne_zero_376 h_ne_zero_1056 L h_loc_2947 h_loc_21710 w hw σ hF
  have h_loc_16296 : σ l = l := hF l hl
  have h_loc_8049 : σ β = β := hF β h_ne_zero_376
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, h_le_1960⟩ := exists_nat_mul_mem_lattice L β h_ne_zero_1056 h_loc_21710 w hbw
  obtain ⟨L', hL'⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L w N hN h_le_1960
  have h_loc_7642 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (σ l)) = residue_matrix_condition_6.f (σ l) := by rw [h_loc_16296]; exact h_loc_2947
  obtain ⟨-, exists_det_difference_representation, -⟩ := period_point_uniformization l L h_loc_2947
  obtain ⟨-, h_loc_19213, h_surj_27⟩ := period_point_uniformization (σ l) L h_loc_7642
  obtain ⟨w'', hw''⟩ := h_surj_27 (map_of_real_mul σ l (period_point L l w))
  have h_loc_11369 : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← h_loc_19213, mul_mem_lattice_iff_smul_eq_zero (σ l) L h_loc_7642 N w'', hw'', ← map_nsmul, ← mul_mem_lattice_iff_smul_eq_zero l L h_loc_2947 N w,
      (exists_det_difference_representation _).2 h_le_1960, map_zero]
  obtain ⟨L'', h_loc_9724⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L w'' N hN h_loc_11369
  obtain ⟨e2, spe_100⟩ := hG σ l L L h_loc_2947 h_loc_7642 w N hN h_le_1960 L' hL' w'' hw'' L'' h_loc_9724
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero h_ne_zero_1056
  have h_ne_zero_1086 : L'.lattice = (scale_period_pair L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, mem_scaled_lattice_iff_inv_mul_mem_1, inv_inv, ← hw z]
  obtain ⟨f2, map_ring_bifiltration_exp_mul_exp⟩ := value_eq_of_range_eq L' _ h_ne_zero_1086
  obtain ⟨s2, mul_vec_eq_zero_of_det_ne_zero⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property L (scale_period_pair L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, matrix_submodule_bound_combined⟩ := fixes_weierstrass_invariants σ l h_loc_16296 L h_loc_2947
  have h_loc_3002 : L''.lattice = L'.lattice := by
    refine EllipticFunctionArithmetic.J.elliptic_differential_identity L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, h_loc_8049, t2]
    · rw [spe_100, map_ring_bifiltration_exp_mul_exp, mul_vec_eq_zero_of_det_ne_zero, map_mul, map_pow, map_inv₀, map_inv₀, h_loc_8049, matrix_submodule_bound_combined]
  have h_mem_660 : w'' ∈ L'.lattice := by
    rw [← h_loc_3002]
    exact (h_loc_9724 w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 h_mem_660
  rw [period_point_transport σ l (hF l hl) L (period_point L l w) w'' hw''.symm]
  obtain ⟨log_height_add_le_of_finrank_le, -, -⟩ := period_point_uniformization l L h_loc_2947
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, log_height_add_le_of_finrank_le, period_point_int_mul l L h_loc_2947, (exists_det_difference_representation _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

namespace EllipticFunctionArithmetic.G

theorem period_field_of_weierstrass_condition (hG : weierstrass_arithmetic_condition_31) : period_point_stability_of_lattice_relation := WeierstrassCoordinates_2.integrality_of_weierstrass_condition hG

end EllipticFunctionArithmetic.G
