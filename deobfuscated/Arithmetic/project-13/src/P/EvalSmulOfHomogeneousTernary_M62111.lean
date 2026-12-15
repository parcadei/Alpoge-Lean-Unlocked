import P.InfinitePlaceApplyLeHouse_M42504
import P.PadicInvNormLeOfDvd_M01568
import P.ExistsSmallPrincipalMultiple_M79669

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open scoped nonZeroDivisors

namespace bounded_bezout_relation
variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_forall_le (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem infinite_place_sub_mul_le (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem log_height_le_of_house_le (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : lie_hom_of_commutator x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem height_le_log_add_of_house_bound (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    lie_hom_of_commutator x ≤ Real.log B + lie_hom_of_commutator y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc lie_hom_of_commutator x ≤ Real.log (B * max 1 (house (y : F))) :=
        log_height_le_of_house_le x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + lie_hom_of_commutator y := Real.log_mul (by linarith) (by linarith)

theorem fractional_span_norm_estimate (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < degree_exponential_bound F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * degree_exponential_bound F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * number_field_height_constant_1 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * degree_exponential_bound F) ^ finrank ℚ F := by
            rw [number_field_height_constant_1, ← Real.log_pow, Real.exp_log (by positivity)]

end bounded_bezout_relation

open bounded_bezout_relation in
theorem bounded_bezout_of_independence (hB : integral_basis_linear_independence_condition) (hR : integral_basis_independence_condition) (hC : shifted_polynomial_field_degree_condition) :
    bounded_bezout_relation := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ degree_exponential_bound F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := fractional_span_norm_estimate x y hx (by linarith) hN
  obtain ⟨u, h_mem_1432, hu⟩ := hB F _ (fun _ => 3 * degree_exponential_bound F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_1432
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := degree_exponential_bound F with h_arg_11858
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : number_field_height_constant_1 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h_loc_102 : house (M : F) ≤ (3 * μ) ^ 2 :=
      house_le_of_forall_le _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc lie_hom_of_commutator M ≤ Real.log ((3 * μ) ^ 2) := log_height_le_of_house_le M (one_le_pow₀ (by linarith)) h_loc_102
      _ = 2 * number_field_height_constant_1 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      house_le_of_forall_le _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (infinite_place_apply_le_house_1 w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := height_le_log_add_of_house_bound (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (infinite_place_sub_mul_le w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have h_loc_20287 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h_loc_20287 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine house_le_of_forall_le _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (infinite_place_apply_le_house_1 w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := height_le_log_add_of_house_bound (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

variable {F : Type} [Field F] [NumberField F]

private theorem eval_smul_of_homogeneous_ternary {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra eva_108
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero eva_108)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem eval_ne_zero_of_proportional {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (wed_100 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have weierstrass_root_parameters : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [weierstrass_root_parameters]
  rw [eval_smul_of_homogeneous_ternary hG, eval_smul_of_homogeneous_ternary hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) wed_100 h1.symm

private theorem log_height_le_log_add_log {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    lie_hom_of_commutator x ≤ Real.log B := by
  unfold lie_hom_of_commutator
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem log_height_le_of_house_bound {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    lie_hom_of_commutator x ≤ H := by
  unfold lie_hom_of_commutator
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem ridout_reduction_of_small_coordinates (hB : exists_small_integral_coordinates) (hC : shifted_polynomial_field_degree_condition) (hSC : w_arith.ridout_form_condition.has_common_zero_2)
    (hSA : w_arith.ridout_form_condition.binary_form_shear_laws) (hSK : w_arith.ridout_form_condition.specialized_integral_coeff_bound)
    (hV : w_arith.ridout_form_condition.polynomial_height_condition_2)
    (hR : w_arith.ridout_form_condition.has_smooth_point) (hTS : w_arith.ridout_form_condition.homogeneous_ratio_invariance)
    (h_loc_14443 : w_arith.ridout_form_condition.binary_eval_shear_invariance) : arithmetic_degree_condition_1 := by
  intro F _ _ q G H a b hG hH hcoeff hb wed_100 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, h_loc_5752, hnorm⟩ := hB F a b hb
  set h := AbcStatement_1.ht ((a : F) / b)
  set μ := degree_exponential_bound F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hne_106 : G ≠ 0 := by rintro rfl; simp at wed_100
  have h_lt_965 : 0 < μ := by linarith
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_5018 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have h_lt_325 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have log_height_linear_family : 0 ≤ h := by linarith
  have h_le_7457 : Real.log (3 * μ * Real.exp h) = number_field_height_constant_1 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp log_height_linear_family]
  have h_loc_24215 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul h_lt_965.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (h_loc_5752 w).1
  obtain ⟨j, hj, h_le_4151, hwx⟩ := hSC F q G hne_106 hG a₁ b₁ _ h_loc_24215
  obtain ⟨-, h_arg_9907, h_arg_7594, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have com_102 : eval ![a₁ + j * b₁, b₁] (binary_polynomial_component j G) = eval ![a₁, b₁] G := h_arg_9907 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_ne_zero_of_proportional hG hb₁ hab wed_100
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hlo_136 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_lt_840 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_loc_9470 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_576 : ∀ i, lie_hom_of_commutator (G.coeff i) ≤ H := fun i => log_height_le_of_house_bound hH (hcoeff i)
  have h_loc_18716 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → lie_hom_of_commutator c ≤
      h + number_field_height_constant_1 F :=
    fun c hc => (log_height_le_log_add_log hB1 hc).trans h_le_7457.le |>.trans (by linarith)
  have ha₁ : lie_hom_of_commutator a₁ ≤ h + number_field_height_constant_1 F := h_loc_18716 a₁ fun w => (le_max_left _ _).trans (h_loc_5752 w).2
  have h_le_6015 : lie_hom_of_commutator b₁ ≤ h + number_field_height_constant_1 F := h_loc_18716 b₁ fun w => (le_max_right _ _).trans (h_loc_5752 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_le_6015, ?_,
      ?_, ?_, ?_⟩
  · show w_arith.ridout_form_condition.eval_bivariate (w_arith.ridout_form_condition.finite_polynomial_system_estimate (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_arg_7594]
    exact h_le_4151
  · rw [com_102]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (h_loc_5752 w).2
      have h_loc_7283 := (le_max_right _ _).trans (h_loc_5752 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (log_height_le_log_add_log (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), h_le_7457]
    linarith [Real.log_le_log (by positivity) h_lt_840]
  · rw [hlo_136]; exact hnorm
  · rw [com_102]
    refine (hV F q G H a₁ b₁ hG hH h_le_576).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_le_6015]
  · have h_loc_1568 := hR F q (w_arith.ridout_form_condition.finite_polynomial_system_estimate (j : 𝓞 F) G) _ _ hb₁
      (show w_arith.ridout_form_condition.eval_bivariate _ _ _ ≠ 0 by rw [h_arg_9907]; exact hv₁)
    rw [h_loc_14443, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hlo_136] at h_loc_1568
    rw [div_le_iff₀ h_loc_9470]
    have : local_polynomial_height_1 q G a b = w_arith.ridout_form_condition.binary_eval_weight q G a b := rfl
    rw [this]
    exact h_loc_1568.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH h_le_576 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left h_lt_840 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open Ari_102.Pri_101.PrimeSupport_2 (ex)

private theorem eval_rename_first_pair {R : Type} [CommRing R] {r : ℕ} (z : polynomial_parameter_space_1 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : polynomial_parameter_space_1 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : polynomial_parameter_space_1 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem one_le_place_product {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem lower_bound_log_residue_norm (hL : shifted_number_field_polynomial_relation) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        log_residue_norm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have exh_100 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [exh_100] at key
  nlinarith

theorem polynomial_estimate_of_bezout : ∀ (_ : shifted_polynomial_field_degree_condition) (_ : shifted_number_field_polynomial_relation) (_ : arithmetic_degree_condition_1) (_ : shifted_relation_arithmetic_condition)
    (_ : arithmetic_polynomial_bound_7) (_ : small_bezout_coefficients) (_ : bounded_bezout_relation), arithmetic_height_condition_7 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_loc_16179 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, h_le_2154, h_loc_8379, hnorm, h_loc_2689, h_loc_1568, h_loc_24145⟩ :=
    hP F q G H a b hG hH h_loc_16179 hb hab hh
  set Y := eval ![x, y] (binary_polynomial_component j G) with h_loc_21456
  obtain ⟨β, ζ, s₀, h_loc_2070, hs₀, h_arg_11668, h_le_2146, h_arg_13311⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, h_arg_14066, h_loc_19888, hlu, h_arg_2491, h_loc_4271, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have h_ne_zero_999 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have h_le_170 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) h_ne_zero_999
  have h_loc_16884 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    one_le_place_product x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, h_arg_6330, h_arg_7982⟩ := hS F β ζ s₀ (x ^ K * ψ) h_loc_2070 h_le_170 h_loc_16884
  obtain ⟨s', t', M, h_loc_9115, first_period_eq, h_le_912, hlt', h_loc_2276⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_loc_23286 : AbcStatement_1.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ log_residue_norm x :=
    lower_bound_log_residue_norm hL x hx0 _ fun w => (hw w).2
  have hlφ : log_residue_norm (x ^ K * ψ) = K * log_residue_norm x + log_residue_norm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) h_ne_zero_999).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have h_le_2411 : lie_hom_of_commutator (x ^ K * ψ) ≤ K * lie_hom_of_commutator x + lie_hom_of_commutator ψ := by
    linarith [(w_arith.F.integral_extension_condition_holds_2 F (x ^ K) ψ).1, w_arith.F.height_pow_le_3 w_arith.F.integral_extension_condition_holds_2 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      value_ne_zero_iff_is_unit_at := hY
      ne := ⟨hs₀, hn₀, first_period_eq, hx0, h_le_170⟩
      coeff := h_loc_24145
      const := ⟨h_arg_11668, h_arg_14066, h_le_912⟩
      value := h_loc_2689
      point := ⟨h_le_2154, h_loc_8379, h_loc_23286⟩
      unit := ⟨h_le_2146, h_arg_13311⟩
      local_exponent_sum_sub_correction := ?_
      arithmetic_polynomial_spec := ?_
      sizes := ⟨h_arg_6330, (by linarith : lie_hom_of_commutator ρ' ≤ lie_hom_of_commutator β + 3 * number_field_height_constant_1 F), h_loc_19888, h_loc_2276, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [witt_lift_of_bivariate_polynomial, eval_rename_first_pair, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_loc_21456]
    · rw [← h_loc_2070]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_loc_9115
  · show K * log_residue_norm x + ((1 - 2 / (r : ℝ)) * log_residue_norm Y - local_polynomial_height_1 q G a b - number_field_height_constant_1 F) ≤
      log_residue_norm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show lie_hom_of_commutator (x ^ K * ψ) ≤ K * lie_hom_of_commutator x + log_residue_norm Y + r ^ 4 * number_field_height_constant_1 F
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1

end
