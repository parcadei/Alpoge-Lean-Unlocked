import P.Bounded_M85888
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm

namespace NumberFieldIntegers_1
variable {F : Type} [Field F] [NumberField F]

theorem padic_inv_norm_le_of_dvd (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem log_height_le_finrank_mul (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem separable_place_extension : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem one_le_abs_norm (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem prod_norm_embeddings_eq_abs_norm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem height_prod_le_add (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine log_height_le_finrank_mul _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (padic_inv_norm_le_of_dvd _ φ) (padic_inv_norm_le_of_dvd _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem commutator_size_add_le (x y : 𝓞 F) : lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine log_height_le_finrank_mul _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (padic_inv_norm_le_of_dvd _ φ) (padic_inv_norm_le_of_dvd _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (lie_hom_of_commutator x) (lie_hom_of_commutator y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc lie_hom_of_commutator (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 := by linarith

theorem norm_neg_2 (x : 𝓞 F) : lie_hom_of_commutator (-x) = lie_hom_of_commutator x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold lie_hom_of_commutator
  rw [this]

theorem commutator_height_mul_bound (x y : 𝓞 F) (hy : y ≠ 0) :
    lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y := by
  classical
  have h_loc_12124 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prod_norm_embeddings_eq_abs_norm y
  have hN1 := one_le_abs_norm y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have h_mem_588 : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (padic_inv_norm_le_of_dvd (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              separable_place_extension]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (padic_inv_norm_le_of_dvd _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' h_mem_588 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h_loc_12124)) (log_height_le_finrank_mul _ hB key)
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc lie_hom_of_commutator x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub exists_normalized_moment_derivative,
            Nat.cast_one]
        rfl

theorem log_residue_norm_bounds (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ finrank ℚ F * lie_hom_of_commutator x := by
  have h1 := one_le_abs_norm x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (norm_height_le_finrank_mul x)⟩
  unfold log_residue_norm derivation_finset_prod
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem log_residue_norm_mul_1 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : log_residue_norm (x * y) =
    log_residue_norm x + log_residue_norm y := by
  have h1 := one_le_abs_norm x hx
  have h2 := one_le_abs_norm y hy
  unfold log_residue_norm
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem log_height_int_cast (n : ℤ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    log_height_le_finrank_mul _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have eva_108 : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, separable_place_extension]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := eva_108
  have has_independent_restrictions : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := padic_inv_norm_le_of_dvd (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold lie_hom_of_commutator derivation_finset_prod
  rw [le_antisymm hle' has_independent_restrictions]

theorem log_residue_norm_int_cast_1 (n : ℤ) : log_residue_norm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold log_residue_norm
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end NumberFieldIntegers_1

theorem integral_extension_condition_holds_2 : arithmetic_point_stability := by
  intro F _ _ x y
  exact ⟨NumberFieldIntegers_1.height_prod_le_add x y, NumberFieldIntegers_1.commutator_size_add_le x y, NumberFieldIntegers_1.norm_neg_2 x,
      integer_invariant_nonneg x,
    fun hy => NumberFieldIntegers_1.commutator_height_mul_bound x y hy, fun hx => NumberFieldIntegers_1.log_residue_norm_bounds x hx,
    fun hx hy => NumberFieldIntegers_1.log_residue_norm_mul_1 x y hx hy,
    fun n => ⟨NumberFieldIntegers_1.log_height_int_cast n, NumberFieldIntegers_1.log_residue_norm_int_cast_1 n⟩⟩

end w_arith.F
