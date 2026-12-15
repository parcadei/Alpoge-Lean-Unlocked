import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.MulMemLatticeIffSmulEqZero_M52327
import P.EventuallySiegelFamilyEstimate_M06559
import P.EllipticIntermediateFieldBound_M28746
import P.PeriodPointIntMul_M07961
import P.MarkedLabelAlgebraMap_M61209
import P.CurveLevelLeHeightBoundPow_M08667

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassReduction

noncomputable section

theorem cast_le_admissible_vector_bound {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (residue_matrix_condition_6.is_admissible_complex_vector A B m : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B n : ℝ) := by
  unfold residue_matrix_condition_6.is_admissible_complex_vector
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem complex_block_assembly : EllipticFunctionArithmetic.G.assemble_complex_blocks := by
  intro A B hA hU F hF x y N hx hy h_loc_16230 hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_le_2560 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hlo_200, level_ne_one, hlj, F', h_le_4701, h_arg_7072, h_arg_3690, h_lt_600⟩ := EllipticFunctionArithmetic.G.intermediate_field_integer_bound_2 F hF (modular_function τ) hx
  obtain ⟨L, -, hc⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion l hlo_200 level_ne_one
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ) = modular_function τ := by
    rw [EllipticFunctionArithmetic.G.WeierstrassExtensions.period_factor_eq_ratio_factor, div_one, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
  have h_loc_132 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = modular_function τ := (EllipticFunctionArithmetic.J.elliptic_analytic_property.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_le_610⟩ := EllipticFunctionArithmetic.J.elliptic_analytic_property.2.2 _ L (hj0.trans h_loc_132.symm)
  have pair_entry_mem_adjoin : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ).lattice : Set ℂ) := by
      rw [h_le_610]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_le_2560
  have h_le_1960 : (N : ℂ) * (s / N) ∈ L.lattice := (pair_entry_mem_adjoin _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have stable_subspace_of_commuting_span : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_le_3285
    obtain ⟨m, n, e⟩ := (pair_entry_mem_adjoin _).1 h_le_3285
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have spe_100 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := EllipticFunctionArithmetic.J.WeierstrassAnalysis.period_relation_trivial τ spe_100
    have hk' : (k : ℤ) = N * m := by linarith
    have h_loc_25007 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_loc_22265 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L (s / N) N hN h_le_1960
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_loc_23428 : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (pair_entry_mem_adjoin _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (pair_entry_mem_adjoin _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_loc_7449 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' = modular_function τ' := by
    rw [← EllipticFunctionArithmetic.G.WeierstrassExtensions.period_identity_of_lattice_eq _ _ h_loc_23428, EllipticFunctionArithmetic.G.WeierstrassExtensions.period_factor_eq_ratio_factor, hq, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
  have h_loc_11619 : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra eva_108
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact eva_108 ⟨n, rfl⟩
    exact h_loc_16230 (h_loc_132 ▸ (EllipticFunctionArithmetic.J.modular_integer_bound _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := EllipticFunctionArithmetic.G.WeierstrassReduction.stab_of_indep_imp EllipticFunctionArithmetic.G.analytic_weierstrass_field_criterion F' l h_arg_7072 L hc h_loc_11619 (s / N) N hN h_le_1960 L' hL'
    (by rw [h_loc_7449]; exact h_le_4701 hy)
  have hao : addOrderOf (period_point L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(EllipticFunctionArithmetic.G.WeierstrassExtensions.mul_mem_lattice_iff_smul_eq_zero l L hc _ N).1 h_le_1960,
      fun m hm hm0 h => ?_⟩
    exact absurd (stable_subspace_of_commuting_span m hm0 ((EllipticFunctionArithmetic.G.WeierstrassExtensions.mul_mem_lattice_iff_smul_eq_zero l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, h_arg_7072⟩
  have hst : residue_matrix_condition_6.curve_level_condition (residue_matrix_condition_6.MarkedLabel lF) N :=
    EllipticFunctionArithmetic.G.weierstrass_series_ideal_1 F' h_arg_3690 lF hlo_200 level_ne_one (period_point L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have h_loc_13677 : (residue_matrix_condition_6.MarkedLabel (lF : ℂ)).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel (lF : ℂ)).Δ = modular_function τ := hlj
  have hno : char_zero_weierstrass_curve_condition (residue_matrix_condition_6.MarkedLabel lF) := EllipticFunctionArithmetic.G.elliptic_intermediate_field_bound_1 F' h_arg_3690 lF (by rw [h_loc_13677]; exact h_loc_16230)
  have : NumberField F' := {}
  have hΔ : (residue_matrix_condition_6.MarkedLabel lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, EllipticFunctionArithmetic.G.WeierstrassReduction.marked_label_algebra_map, (legendre_invariants _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hlo_200)) (pow_ne_zero _ this) e
  have : (residue_matrix_condition_6.MarkedLabel lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := EllipticFunctionArithmetic.G.weierstrass_number_field_estimate_6 A B hA hU F' (residue_matrix_condition_6.MarkedLabel lF) N hno hst
  refine htop.trans ?_
  unfold exists_minor_with_bounded_coordinates_1
  have hk := cast_le_admissible_vector_bound (by linarith : (0 : ℝ) ≤ A) B h_lt_600
  have h0 : (0 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have h_loc_8159 : (0 : ℝ) ≤ residue_matrix_condition_6.curve_height_constant := by unfold residue_matrix_condition_6.curve_height_constant; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)
  have h2 : 2 * residue_matrix_condition_6.curve_height_constant * (residue_matrix_condition_6.is_admissible_complex_vector A B (Module.finrank ℚ F') : ℝ) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) ≤
      2 * residue_matrix_condition_6.curve_height_constant * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ F) : ℝ) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * residue_matrix_condition_6.curve_height_constant)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end EllipticFunctionArithmetic.G.WeierstrassReduction

namespace EllipticFunctionArithmetic.G

theorem complex_block_assembly_1 : assemble_complex_blocks := WeierstrassReduction.complex_block_assembly

end EllipticFunctionArithmetic.G
