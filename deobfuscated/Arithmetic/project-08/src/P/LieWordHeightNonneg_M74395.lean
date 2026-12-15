module
public import P.BoundedDegreeValues_M35595
public import P.AdjoinInvEqAdjoin_M35897

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

namespace theta_field_bound
open absolute_value_valuation_compatibility_3

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem integral_basis_at_infinity [CharZero k] (h_loc_16134 : dedekind_extension_property) (𝓑 : Med_100 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.Smooth_1 := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have exc_101 : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_finite_24 : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [Med_100.s]
  apply differential_span_criterion exc_101
  · refine (h_loc_16134 k K 𝓑.t _ ht h_finite_24).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := trace_mul_dual_eq_coord 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_mem_of_integral_coeffs _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_mem_of_integral_coeffs _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have h_finite_115 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [adjoin_inv_eq_adjoin_1]; exact h_finite_24
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (h_loc_16134 k K 𝓑.t⁻¹ _ hti h_finite_115).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (adjoin_inv_eq_adjoin_1 (k := k) 𝓑.t ▸ aeval_mem_of_integral_coeffs _ _)) (pow_mem ht' _))
    have h := trace_mul_dual_eq_coord 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [adjoin_inv_eq_adjoin_1, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := neg_div_pow_eq_neg_mul_inv_pow exc_101 (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section CommonModulusApproximation_1
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem ht_nonneg_of_number_field (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem lie_word_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

omit [NumberField F] in
private theorem degree_le_mono {P : F[X][X]} {n n' : ℕ} (h : DegreeLe_1 P n) (hn : n ≤ n') : DegreeLe_1 P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, degree_le_mono hA hg, h_le_2249.trans hg, fun i j => (h_loc_8034 i j).trans hH,
    fun j => (h_ne_zero_85 j).trans hH, he⟩

private theorem mul_one_add_le_scaled {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end CommonModulusApproximation_1

end theta_field_bound

open theta_field_bound

theorem number_field_valuation_criterion_11 : valuation_bound_condition_17 := by
  intro h_loc_3054 h_loc_18716 h_loc_23921 h_loc_10644 h_loc_16134 _ G G' blo_104 hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ exists_weighted_homogeneous_monic_relation hH
  have hG : Num_100 G := blo_104.1
  have h_loc_18270 : jump_1 G g ≤ G' g := by simpa using blo_104.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, ten_101, -, -⟩ := h_loc_23921 G hG
  have h3 : G^[3] g ≤ jump_1 G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using ten_101 1 (by norm_num) g)
  have h_ne_zero_173 : 0 ≤ H := (lie_word_height_nonneg P₀).trans hH
  obtain ⟨t, y, P, e, hP, h_monic_17, h_loc_17362, h_arg_4053, he, ht₀, hy₀, h_loc_2761, hinf⟩ :=
    h_loc_3054 G hG F K P₀ t₀ y₀ g H hK hP₀ exists_weighted_homogeneous_monic_relation hH
  obtain ⟨𝓑, rfl, hfin, h_loc_22637, hcard, hd, hbasis, htable⟩ :=
    h_loc_18716 h_loc_23921 h_loc_10644 h_loc_16134 G hG hrep F K t y P e g H hK hP h_monic_17 h_loc_17362 h_arg_4053 he h_ne_zero_173 h_loc_2761 hinf
  have h_le_5658 : G^[3] g ≤ G' g := h3.trans h_loc_18270
  have h_le_7456 : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => mul_one_add_le_scaled h_ne_zero_173 hb
  refine ⟨𝓑, P, y, ⟨hK, hP, degree_le_mono h_loc_17362 h_le_5658, h_arg_4053.trans (h_le_7456 h_le_5658),
    integral_basis_at_infinity h_loc_16134 𝓑 hfin h_loc_22637, hfin, h_loc_22637, hcard.trans h_loc_18270, fun l => (hd l).trans h_loc_18270,
    fun l => ⟨submodule_limit_model_mono_1 (hbasis l).1 h_loc_18270 (h_le_7456 h_loc_18270), submodule_limit_model_mono_1 (hbasis l).2 h_loc_18270 (h_le_7456 h_loc_18270)⟩,
    fun l l' a j => (htable l l' a j).trans (h_le_7456 h_loc_18270)⟩,
    submodule_limit_model_mono_1 ht₀ h_le_5658 (h_le_7456 h_le_5658), submodule_limit_model_mono_1 hy₀ h_le_5658 (h_le_7456 h_le_5658)⟩

end Corollaries_1.Curves_1
