import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

namespace SiegelGeometry

open Complex Matrix

variable {g : ℕ}

private lemma ex_int_cast (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma exists_congruence_of_ex_eq {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma double_pair_mem_algebraic_numbers {M : ℕ} (hM : 0 < M) : dou_100 M ∈ F.Alg_100 := by
  show dou_100 M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : dou_100 M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold dou_100 ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma countable_algebraic_numbers : Countable F.Alg_100 := by
  have : (F.Alg_100 : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma mem_algebraic_numbers_of_is_algebraic {x : ℂ} (hx : IsAlgebraic F.Alg_100 x) : x ∈ F.Alg_100 := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end SiegelGeometry

theorem SiegelGeometry.DifferentialMatrices.local_adjoint_relation_of_height_bound : SiegelGeometry.continuous_polynomial_condition_17 → SiegelGeometry.mv_polynomial_growth_condition_1 → SiegelGeometry.polynomial_elimination_condition_11 → SiegelGeometry.F.complex_automorphism_orbit_laws → SiegelGeometry.adjoint_relation_of_local_coordinates := by
  intro h_loc_19313 h_loc_7457 h_loc_4867 h_loc_3911 g M hM h_arg_5477
  have key : ∀ σ : ℂ ≃+* ℂ, σ (SiegelGeometry.dou_100 M) = SiegelGeometry.dou_100 M → ∀ p ∈ SiegelGeometry.exi_130 g, ∃ p' u, SiegelGeometry.GaloisLevelCompatibility σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (SiegelGeometry.number_field_evaluation_estimate M p c) = κ * SiegelGeometry.number_field_evaluation_estimate M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, uniform_intermediate_valuation_condition_1, k, hu, hk⟩ := h_arg_5477 σ p hp
    refine ⟨p', u, uniform_intermediate_valuation_condition_1, ?_⟩
    obtain ⟨n, rfl⟩ := SiegelGeometry.exists_congruence_of_ex_eq hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, wed_100⟩ := uniform_intermediate_valuation_condition_1.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : SiegelGeometry.power_series_order_ideal g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : SiegelGeometry.power_series_order_ideal g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := wed_100 M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (h_loc_7457 g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, SiegelGeometry.ex_int_cast, one_mul] at h2
    rw [hy, hw] at h1
    unfold SiegelGeometry.number_field_evaluation_estimate
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, uniform_intermediate_valuation_condition_1, κ, hκ, wed_100⟩ := key σ hσ p hp
    refine ⟨p', u, uniform_intermediate_valuation_condition_1, hp, uniform_intermediate_valuation_condition_1.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [wed_100 c, hκ]
  · have hE := SiegelGeometry.countable_algebraic_numbers
    refine SiegelGeometry.mem_algebraic_numbers_of_is_algebraic ((h_loc_3911 SiegelGeometry.F.Alg_100 hE).2.1 _ ?_)
    refine ((h_loc_19313 g).1.image fun q => SiegelGeometry.tangent_minor_cross_identity M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, uniform_intermediate_valuation_condition_1, κ, hκ, wed_100⟩ := key σ (hσ _ (SiegelGeometry.double_pair_mem_algebraic_numbers hM)) p hp.1
    refine ⟨p', h_loc_4867 g σ p p' u uniform_intermediate_valuation_condition_1 hp, ?_⟩
    simp only [SiegelGeometry.tangent_minor_cross_identity, map_div₀, wed_100]
    rw [mul_div_mul_left _ _ hκ]
