import P.InvariantFamilyPolynomialBounds_M48614
import P.Jump_M35996
import P.HeightMulLe_M26584
import P.NumberFieldPolynomialBoundHolds_M93010

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family Height
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

namespace polynomial_specialization_condition_4

def polynomial_complexity_bound_3 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem add_mul_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.lev_100 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.mat_101 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem genus_condition_mono {γ ι ζ φ : Type} {𝒜 : SeparatingFormFamily γ ι ζ φ} {g g' : ℕ} (h : invariant_family_polynomial_bounds g 𝒜) (hg : g ≤ g') :
    invariant_family_polynomial_bounds g' 𝒜 :=
  ⟨effective_form_bound_mono h.1 hg, ⟨h.2.1.1.trans hg, fun k => effective_form_bound_mono (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => effective_form_bound_mono ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => effective_form_bound_mono ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem height_pow_le (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, analytic_image_condition_3.height_singleton_le, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := analytic_image_condition_3.height_mul_le_2 (x ^ i) x
    push_cast
    linarith

theorem height_sum_range_le (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, analytic_image_condition_3.height_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := analytic_image_condition_3.ht_add_le (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem height_eval_nested_le {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (eval_nested_mv_polynomial c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : Quo_100 g (Sum.elim c t) (eval_nested_mv_polynomial c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (eval_nested_mv_polynomial c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hne_106

theorem height_eval_nested_polynomial_le {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : height_polynomial_bound g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (theta_pos_1 : ht ϑ ≤ L) :
    ht (eval_polynomial_mv_polynomial c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have exh_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_eq_sum_range]
  have h_loc_5629 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (eval_nested_mv_polynomial c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := analytic_image_condition_3.height_mul_le_2 (eval_nested_mv_polynomial c t (P.coeff i)) (ϑ ^ i)
    have h2 := height_pow_le ϑ i
    have h3 := height_eval_nested_le hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement_1.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have exists_weighted_homogeneous_monic_relation : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), eval_nested_mv_polynomial c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (eval_nested_mv_polynomial c t (P.coeff i) * ϑ ^ i)) :=
        height_sum_range_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum h_loc_5629
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation hB0

theorem effective_coset_polynomial_bound_1 {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : height_polynomial_bound g P) (hD : Bounded_1 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (blo_104 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (theta_pos_1 : ht ϑ ≤ (g + 1) * J) :
    ht (eval_polynomial_mv_polynomial c t ϑ P / eval_nested_mv_polynomial c t D) ≤ polynomial_complexity_bound_3 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := height_eval_nested_polynomial_le hQ hP c t ϑ hL hc ht' theta_pos_1
  have h2 := height_eval_nested_le hQ hD c t hc ht'
  have h3 := analytic_image_condition_3.height_div_le_2 (eval_polynomial_mv_polynomial c t ϑ P) (eval_nested_mv_polynomial c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hne_106
    linarith
  have abv_100 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left abv_100 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold polynomial_complexity_bound_3
  push_cast
  nlinarith

end Height

end polynomial_specialization_condition_4

open polynomial_specialization_condition_4 analytic_image_condition_3 in
theorem arithmetic_specialization : polynomial_specialization_condition_4 := by
  intro denominator G G' hGG' bounded_representation_of_valuation_tests merge presentation_relation input h_arg_8081 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn h_arg_10366 h_loc_17562 hsize hcover hδ analytic_geometry hr
  classical
  have hG := hGG'.1
  have exists_bihomogeneous_coordinates := number_field_polynomial_bound_holds_6
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have prime_bound_le : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_arg_1545, h_loc_12969, h_loc_16654, hpres⟩ := presentation_relation γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (genus_condition_mono hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (genus_condition_mono hcover (by omega)) (effective_form_bound_mono h_arg_1545 (by omega)) (effective_form_bound_mono h_loc_12969 (by omega))
    (fun l => effective_form_bound_mono (h_loc_16654 l) (by omega))
  obtain ⟨FiniteReductionBounds, h_loc_13822⟩ : ∃ FiniteReductionBounds : ℕ, FiniteReductionBounds = polynomial_complexity_bound_3 G g := ⟨_, rfl⟩
  obtain ⟨NormalizedWeightCoordinates, h_arg_906, h_loc_4948⟩ := merge ζ φ d (n * k) (FiniteReductionBounds + g * g + g) (FiniteReductionBounds : ℝ) (by omega)
    (by exact_mod_cast (show FiniteReductionBounds ≤ FiniteReductionBounds + g * g + g by omega))
  obtain ⟨km, global_bound_of_local_estimates_1⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + NormalizedWeightCoordinates + (g + 1) ^ 4 := ⟨_, rfl⟩
  have con_105 : d ≤ g := by omega
  have h_le_2827 : card (σ ⊕ ν) ≤ g := by omega
  have h_le_3848 : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl con_105) h_le_2827) le_rfl
  have h_ne_94 : d * card γ ≤ g * g := Nat.mul_le_mul con_105 (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have h_le_515 : k + 1 ≤ km := by omega
  have h_lt_412 : 0 < km := by omega
  have h_loc_21313 : (NormalizedWeightCoordinates : ℝ) ≤ km := by exact_mod_cast (show NormalizedWeightCoordinates ≤ km by omega)
  have det_ne_zero_1 : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have h_loc_24560 : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have h_loc_6575 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_loc_21150 : (0 : ℝ) < km := by exact_mod_cast h_lt_412
  have h_loc_21883 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_loc_21150 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_loc_6575 prime_bound_le.le, hδ]
  obtain ⟨polynomial_size_bound_5, h_le_8841⟩ : ∃ polynomial_size_bound_5 : ℕ, polynomial_size_bound_5 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_loc_8490 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_5449 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_arg_8200, h_le_5234, h_arg_723⟩ := bounded_representation_of_valuation_tests (Option γ) (IndependentTriple (σ ⊕ ν) φ) (pol_104 ζ φ) (Option σ) den num
    IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) n km d e polynomial_size_bound_5 r hn h_lt_412
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (effective_form_bound_mono h_arg_1545 (by omega)) (fun l => effective_form_bound_mono (h_loc_16654 l) (by omega))
    (by
      have : (g : ℝ) ≤ polynomial_size_bound_5 := by exact_mod_cast (show g ≤ polynomial_size_bound_5 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_lt_453 : 0 < h_arg_8200 := by
    by_contra h
    have : (G polynomial_size_bound_5 : ℝ) * h_arg_8200 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [h_le_5234, this]
  obtain ⟨family_projection_1, h_lt_505⟩ : ∃ family_projection_1 : ℝ,
      family_projection_1 = min 1 (min (h_arg_8200 / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1))) := ⟨_, rfl⟩
  have h_lt_546 : 0 < family_projection_1 := by rw [h_lt_505]; positivity
  have h_le_7990 : family_projection_1 ≤ 1 := by rw [h_lt_505]; exact min_le_left _ _
  have h_le_193 : family_projection_1 ≤ h_arg_8200 / (2 * d * card γ + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_3403 : family_projection_1 ≤ δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1) := by
    rw [h_lt_505]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_ne_zero_1198 : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have h_lt_849 : (0 : ℝ) < 2 * (d + 1) * NormalizedWeightCoordinates + 1 := by positivity
  have h_le_418 : 2 * d * card γ * family_projection_1 ≤ h_arg_8200 := by
    have := (le_div_iff₀ h_ne_zero_1198).mp h_le_193
    linear_combination this + h_lt_546.le
  have h_loc_320 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 ≤ δ / 2 := by
    have := (le_div_iff₀ h_lt_849).mp h_le_3403
    linear_combination this / 2 + h_lt_546.le / 2
  have h_le_3600 : 1 ≤ (G' g : ℝ) * family_projection_1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G polynomial_size_bound_5 + (2 * (d + 1) * NormalizedWeightCoordinates + 1) * g + 1 := ⟨_, rfl⟩
    have analytic_at_of_local_condition : g ≤ G^[0] g := le_rfl
    have length_sq_le : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; show g + 1 ≤ G g; omega
    have h_le_1320 : 1 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; show 1 ≤ G g; omega
    have h_le_5423 : 2 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; show 2 ≤ G g; omega
    have h_le_7174 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_le_6215 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
    have ld : d ≤ G^[0] g := con_105
    have h_le_3464 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have differential_integral_condition_of_trace : d + 1 ≤ G^[1] g := by omega
    have sq := hG.pow_le_span_bounded_monomials l1 h_le_5423
    have definable_exists_finite_coefficient_data := hG.pow_le_span_bounded_monomials l1 h_le_7174
    have a1 := (add_mul_le_iterate hG length_sq_le sq).2
    have a2 := (add_mul_le_iterate hG analytic_at_of_local_condition l1).2
    have a3 := (add_mul_le_iterate hG h_le_1320 a1).1
    have le_one_sub_inv_mul := (add_mul_le_iterate hG a3 a2).1
    have iterate_two_pow_le_ack := (add_mul_le_iterate hG l1 le_one_sub_inv_mul).2
    have iterate_ack_le_higher_ack := (le_of_eq h_loc_13822).trans (add_mul_le_iterate hG iterate_two_pow_le_ack a1).1
    have evr_100 := (add_mul_le_iterate hG analytic_at_of_local_condition analytic_at_of_local_condition).2
    have def_100 := (add_mul_le_iterate hG (add_mul_le_iterate hG iterate_ack_le_higher_ack evr_100).1 analytic_at_of_local_condition).1
    have nm := h_arg_906.trans (hG.apply_le_iterate_succ def_100)
    have c2 := hG.apply_le_iterate_succ (add_mul_le_iterate hG analytic_at_of_local_condition evr_100).1
    have integer_ring_criterion_of_saturation := hG.apply_le_iterate_succ (add_mul_le_iterate hG c2 analytic_at_of_local_condition).1
    have h_loc_9512 := (le_of_eq global_bound_of_local_estimates_1).trans (add_mul_le_iterate hG (add_mul_le_iterate hG integer_ring_criterion_of_saturation nm).1 definable_exists_finite_coefficient_data).1
    have h_loc_10802 := (le_of_eq h_le_8841).trans (add_mul_le_iterate hG (add_mul_le_iterate hG h_loc_9512 c2).1 (add_mul_le_iterate hG h_le_6215 sq).2).1
    have f1 := hG.apply_le_iterate_succ h_loc_10802
    have matrix_submodule_bound_combined := (add_mul_le_iterate hG (add_mul_le_iterate hG (add_mul_le_iterate hG h_le_5423 ld).2 h_le_3464).2 h_le_1320).1
    have integral_base_of_positive_level := (add_mul_le_iterate hG matrix_submodule_bound_combined f1).2
    have prime_condition_of_torsion_uniformization := (add_mul_le_iterate hG (add_mul_le_iterate hG (add_mul_le_iterate hG h_le_5423 differential_integral_condition_of_trace).2 nm).2 h_le_1320).1
    have t10 := (add_mul_le_iterate hG (add_mul_le_iterate hG integral_base_of_positive_level (add_mul_le_iterate hG prime_condition_of_torsion_uniformization analytic_at_of_local_condition).2).1 h_le_1320).1
    have hle_120 : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G polynomial_size_bound_5 + (2 * (d + 1) * NormalizedWeightCoordinates + 1) * g + 1 := by rw [hT]; push_cast; ring
    have h_loc_13828 : (0 : ℝ) ≤ G polynomial_size_bound_5 := Nat.cast_nonneg _
    have lie_103 : (0 : ℝ) ≤ NormalizedWeightCoordinates := Nat.cast_nonneg _
    have pol_110 : 1 ≤ (T : ℝ) * family_projection_1 := by
      rw [h_lt_505, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G polynomial_size_bound_5 + (2 * (d + 1) * NormalizedWeightCoordinates + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_ne_zero_1198, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left h_le_5234 h_ne_zero_1198.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * g + 1) * h_arg_8200 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ h_lt_849, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ h_lt_849.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G polynomial_size_bound_5 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact pol_110.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle_120) h_lt_546.le)
  refine ⟨family_projection_1, h_le_3600, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_loc_16547 theta_pos_1 hD scaled_root_bound hβ hfin hinf horder
  have h_le_2929 : number_field_log_bound F ≤ family_projection_1 * J := hdisc
  have h_le_1291 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_16021 : 0 < J := by
    by_contra h
    have : family_projection_1 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_546.le (not_lt.mp h)
    linarith only [this, h_le_2929, h_le_1291]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_loc_16021.le h_le_7990
    linarith only [this, h_le_2929, h_le_1291]
  have h_le_323 : number_field_log_bound F ≤ J := h_le_2929.trans (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((exists_bihomogeneous_coordinates F).2 x 0).2.2.2.1
  have h_loc_12947 : ∀ m : ℤ, lie_hom_of_commutator (m : 𝓞 F) = derivation_finset_prod m := fun m => ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_loc_14347 : (0 : ℝ) ≤ g * J := by positivity
  have h_le_3681 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right analytic_geometry h_loc_16021.le
  have h_loc_11438 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [h_loc_16021]
  have extension_size_le : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right h_le_7990 h_loc_16021.le
    linarith only [hc i, this, h_loc_14347]
  have h_le_2284 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_loc_16547 l).trans (h_le_3681.trans h_loc_11438)
  have h_le_6918 : ht ϑ ≤ (g + 1) * J := theta_pos_1.trans (h_le_3681.trans h_loc_11438)
  have hz : ∀ f i, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ (FiniteReductionBounds : ℝ) * J := fun f i => by
    rw [h_loc_13822]; exact effective_coset_polynomial_bound_1 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ extension_size_le h_le_2284 h_le_6918
  have h_ne_zero_376 : ∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D ≠ 0 ∧
      ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ (FiniteReductionBounds : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_loc_13822]; exact effective_coset_polynomial_bound_1 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ extension_size_le h_le_2284 h_le_6918⟩
  obtain ⟨UnitRatioConditions, derivation_expansion_with_integral_remainder, h_arg_13163, h_arg_5703, hyc⟩ := denominator F γ c
  obtain ⟨GeometricallyPrimeLinearPresentation, matrix_condition_of_principal_part, h_arg_11125, h_arg_3687, field_condition_of_dehomogenization_1⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (family_projection_1 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, family_projection_1 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (h_loc_16547 l).trans h_le_3681
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_3247 : Real.log UnitRatioConditions ≤ d * (Fintype.card γ * (family_projection_1 * J)) := by
    rw [← hdR]; exact h_arg_5703.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_le_3845 : ∀ g, lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ 2 * d * (Fintype.card γ * (family_projection_1 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_le_6854 : Real.log GeometricallyPrimeLinearPresentation ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact h_arg_3687.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_le_5724 : ∀ l, lie_hom_of_commutator (matrix_condition_of_principal_part l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (field_condition_of_dehomogenization_1 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_loc_6633 : lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) = Real.log UnitRatioConditions := by
    rw [← log_int_cast_nat UnitRatioConditions h_arg_13163, ← h_loc_12947]; norm_cast
  have h_loc_21725 : lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) = Real.log GeometricallyPrimeLinearPresentation := by
    rw [← log_int_cast_nat GeometricallyPrimeLinearPresentation h_arg_11125, ← h_loc_12947]; norm_cast
  have h_le_6394 : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_1 h_loc_16021.le
    linarith only [this]
  obtain ⟨nn, ww, analytic_jet_coordinates, gg, U, M, μ, h_arg_11546, h_arg_10419, h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family, hnorm⟩ :=
    h_loc_4948 F hd J (fun f i => eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D)
      (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b h_le_323 hz h_ne_zero_376 hfin hinf
  obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_loc_5653 : 0 ≤ h_arg_11546 := (h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1
  have h_le_7619 : 0 ≤ h_arg_10419 := (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1
  let x : IndependentTriple (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (GeometricallyPrimeLinearPresentation : 𝓞 F) matrix_condition_of_principal_part)
    (Sum.elim (fun q => if q.2 = 2 then analytic_jet_coordinates q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : pol_104 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let adjoint_conjugate_bracket_coordinates : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (UnitRatioConditions : 𝓞 F) derivation_expansion_with_integral_remainder
  let τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_arg_10419 / J else if q.2 = 3 then (km : ℝ) else h_arg_11546 / J)
        (fun j => if j = 0 then (km : ℝ) else lie_hom_of_commutator M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_arg_11546 / J)
  have hxd : ∀ f s, x (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = analytic_jet_coordinates f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (derivation_expansion_with_integral_remainder g) = algebraMap (𝓞 F) F (UnitRatioConditions : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (matrix_condition_of_principal_part l) = algebraMap (𝓞 F) F (GeometricallyPrimeLinearPresentation : 𝓞 F) * t l
      rw [map_natCast]; exact (field_condition_of_dehomogenization_1 l).1) scaled_root_bound
  dsimp only at hP
  obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
  have h_loc_8291 := fun j s => triple_coordinate_term_eq_sum (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (eval_nested_mv_polynomial c t 𝒜.D)
    (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (analytic_jet_coordinates f : F) * nn f true ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have root_relations : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k)
      / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have height_bound_prod : ∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_arg_3665.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_13163.ne'))
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_11125.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (eva_108 (h_loc_16518 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_10578)
      · exact isUnit_iff_ne_zero.mpr (eva_108 first_period_eq)
    · rw [h_loc_8291, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero height_bound_prod hS0)
  have hden : algebraMap (𝓞 F) F (eval_nested_mv_polynomial c' x den) =
      eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := algebra_map_eval_nested_mv_polynomial _ _ _
  have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_loc_8291, h_loc_8291, hS, root_relations]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) * local_valuation_transfer_of_variable_family⟩
  have h_loc_581 : (NormalizedWeightCoordinates : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_loc_21313 h_loc_16021.le
  have h_loc_7048 : 2 * ((d : ℝ) * (Fintype.card γ * (family_projection_1 * J))) ≤ h_arg_8200 * J := by
    have := mul_le_mul_of_nonneg_right h_le_418 h_loc_16021.le
    linear_combination this
  have h_le_5131 : 0 ≤ (d : ℝ) * (Fintype.card γ * (family_projection_1 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ArithmeticCoordinateBounds den num km h_arg_8200 J c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) := by
    refine ⟨h_le_2929.trans (mul_le_mul_of_nonneg_right ?_ h_loc_16021.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : family_projection_1 ≤ h_arg_8200 := h_le_193.trans (div_le_self h_lt_453.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) ≤ h_arg_8200 * J
        rw [h_loc_6633]
        linear_combination h_le_3247 + h_le_5131 + h_loc_7048
      | some g =>
        show lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ h_arg_8200 * J
        linear_combination h_le_3845 g + h_loc_7048
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) ≤ km * J
          rw [h_loc_21725]
          linear_combination h_le_6854 + hpost + h_le_6394
        | some l =>
          exact ⟨(h_le_5724 l).trans h_le_6394, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (nn f false) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (nn f true) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (analytic_jet_coordinates f) ≤ h_arg_10419 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · show h_arg_10419 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_581
        · refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator (gg f) ≤ km * J
          exact (hyg f).2.trans h_loc_581
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator U ≤ km * J
          exact h_le_3004.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator M ≤ lie_hom_of_commutator M / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · show lie_hom_of_commutator M / J ≤ km
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_323 (Nat.cast_nonneg NormalizedWeightCoordinates))).trans h_loc_581
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lie_hom_of_commutator μ ≤ km * J
          exact h_loc_12434.trans h_loc_581
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show lie_hom_of_commutator (ww f s i) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · show h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
    · intro h0
      have h_loc_23187 : eval_nested_mv_polynomial c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_loc_23187, map_zero])
    · intro l
      show eval_nested_mv_polynomial c' x den * w' l = eval_nested_mv_polynomial c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_eval_nested_mv_polynomial]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_arg_13163.ne', ?_⟩
      rw [log_int_cast_nat UnitRatioConditions h_arg_13163]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_loc_24560 h_loc_16021.le
      linear_combination h_le_3247 + h1 + h2
  have h_le_8437 : 0 ≤ lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) := by
    have := h_loc_18220 M
    positivity
  have h_loc_14545 : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J ≤
      derivation_finset_prod (Algebra.norm ℤ (adjoint_conjugate_bracket_coordinates (.inl (.inr (.inr 0))))) := by
    show _ ≤ derivation_finset_prod (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J =
        d * lie_hom_of_commutator M + d * (h_arg_10419 + ((n * k : ℕ) : ℝ) * h_arg_11546) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * lie_hom_of_commutator M ≤ d * (NormalizedWeightCoordinates * number_field_log_bound F) := mul_le_mul_of_nonneg_left h_loc_13404 (Nat.cast_nonneg d)
    have h_loc_24678 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * number_field_log_bound F ≤ ((d : ℝ) + 1) * NormalizedWeightCoordinates * (family_projection_1 * J) :=
      mul_le_mul_of_nonneg_left h_le_2929 (by positivity)
    have h_c : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_320 h_loc_16021.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_21883 h_loc_16021.le
    linear_combination hnorm + horder + h_a + h_loc_24678 + h_c + h_e
  have extended_function_family : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (UnitRatioConditions : ℤ) → ∀ s : 𝓞 F →+* WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
      witt_homogeneous_certificate p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
        (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) e km := by
    intro p _ hp h_loc_6042 s
    have h_loc_10833 : ¬ p ∣ UnitRatioConditions := fun h => h_loc_6042 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (UnitRatioConditions : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 =
          WittVector.constantCoeff (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_loc_10833 ((CharP.cast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p UnitRatioConditions).mp h0)
    have hu : s (UnitRatioConditions : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_135 := specialization_of_cleared_denominators hI UnitRatioConditions derivation_expansion_with_integral_remainder (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, log_height_linear_family, h_le_6853, h_arg_12484, hQ⟩ := h_loc_17562 p (by omega) _ h_exists_135
    have h_loc_17032 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
      show s (derivation_expansion_with_integral_remainder g) = s (UnitRatioConditions : 𝓞 F) * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ h_arg_11546 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_arg_10419 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_arg_11546 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_loc_17032 m Q A R h log_height_linear_family h_le_6853 h_arg_12484 hQ τ (h_arg_11546 / J) (h_arg_10419 / J) (div_nonneg h_loc_5653 h_loc_16021.le) hτ km hkk'
  have complex_function_pairing := h_arg_723 F hd J _ c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) exists_ad_nilpotent_eigenvector_of_row_pairings h_le_8437 h_loc_14545 extended_function_family
  exact normalized_integral_coordinates exists_bihomogeneous_coordinates _ (GeometricallyPrimeLinearPresentation : 𝓞 F) (Nat.cast_ne_zero.mpr h_arg_11125.ne') (fun l => matrix_condition_of_principal_part (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (field_condition_of_dehomogenization_1 (.inl l)).1) complex_function_pairing

end w_arith.V.EffectiveForm_1.FiniteIndexData
