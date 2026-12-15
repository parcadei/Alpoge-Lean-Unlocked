import P.FinrankAdjoinLeCardOfGaloisLabels_M64002

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open MvPolynomial w_arith.V.EffectiveForm_1

namespace Data_1

variable {ι κ μ ν F : Type} [Field F] (D : Data_1 ι κ μ ν F)

def exi_114 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [exists_exponential_counting_parameters, den, ha, hb]⟩

def gram_form_eq_quadratic_of_sum (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [exists_exponential_counting_parameters, den, hk, hb]⟩

theorem coordinate_eq_ratio (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.exi_114 a b ha hb) = D.y a / D.y b := by
  simp [x, exi_114, exists_exponential_counting_parameters, den]

theorem coordinate_eq_normalized_polynomial (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.gram_form_eq_quadratic_of_sum j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, gram_form_eq_quadratic_of_sum, exists_exponential_counting_parameters, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c)) {g : ℕ}
  (V : D.T → F) (hV : augmented_coordinate_pair_condition g D.x V) (hrel : ∀ l, Bounded_1 g (D.rel l))
include hom hV hrel

theorem derivation_coordinate_ratio (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.exi_114 a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.tangent_1 hom V hV hrel (D.exi_114 a b ha hb)
  rw [show (D.exi_114 a b ha hb).1 = .inl (a, b) from rfl, show D.exists_exponential_counting_parameters (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, differentiable_on_fderiv_apply_X, differentiable_on_fderiv_apply_X, aeval_X, aeval_X] at h
  exact h

theorem normalized_polynomial_log_derivative (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.gram_form_eq_quadratic_of_sum j k b hk hb) / D.x (D.gram_form_eq_quadratic_of_sum j k b hk hb) =
      differentiable_on_fderiv_apply D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.tangent_1 hom V hV hrel (D.gram_form_eq_quadratic_of_sum j k b hk hb)
  rw [show (D.gram_form_eq_quadratic_of_sum j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.exists_exponential_counting_parameters (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := directional_derivative_coordinate_power D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.coordinate_eq_normalized_polynomial, h]
  field_simp

theorem coordinate_weight_base_eq_zero : D.coordinate_weight V D.b₀ = 0 := by
  have h := D.derivation_coordinate_ratio hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.coordinate_weight_eq_minor V _ D.hb₀]
  have e : D.tangent_minor_cross_identity D.b₀ D.hb₀ = D.exi_114 D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem exists_independent_subfamily_span_eq (eva_108 : ∃ a, D.coordinate_weight V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((weighted_family_absolute_value_bound w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          weighted_family_absolute_value_bound w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set paired_coordinate_locus_1 : κ → F := fun j => differentiable_on_fderiv_apply D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : weighted_family_absolute_value_bound w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (paired_coordinate_locus_1 j)) := rfl
  have height_cons_one_le_sum : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.coordinate_weight V D.b₀ = 0
    rw [D.coordinate_weight_base_eq_zero hom V hV hrel, mul_zero]
  have h_loc_12225 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.coordinate_weight V a = 0
    rw [D.coordinate_weight_eq_zero_of_vanishing V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra szp_100
    push_neg at szp_100
    obtain ⟨a, ha⟩ := eva_108
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := szp_100 a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have analytic_growth_bound_of_local_estimates := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -analytic_growth_bound_of_local_estimates + D.y b * height_cons_one_le_sum
    have h_loc_16412 : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have mem_level_three_of_related := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination mem_level_three_of_related + D.y a * h_loc_16412
    have h_loc_13830 : D.y D.b₀ * D.coordinate_weight V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp h_loc_13830).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (paired_coordinate_locus_1 j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have h_lt_1192 : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => h_lt_1192 (by simp only [hS1, h, h_loc_12225 a h]; ring)
    have hVl : V (D.exi_114 a b hya hyb) = S1 a := D.derivation_coordinate_ratio hom V hV hrel a b hya hyb
    have hVx : V (D.exi_114 a b hya hyb) = V (D.exi_114 a b hya hyb) / D.x (D.exi_114 a b hya hyb) *
        D.x (D.exi_114 a b hya hyb) := (div_mul_cancel₀ _ (D.frame_coordinate_ne_zero _)).symm
    have hV0 : V (D.exi_114 a b hya hyb) ≠ 0 := by rw [hVl]; exact h_lt_1192
    refine ⟨D.exi_114 a b hya hyb, w.pos (div_ne_zero hV0 (D.frame_coordinate_ne_zero _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.coordinate_eq_ratio, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (paired_coordinate_locus_1 j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (paired_coordinate_locus_1 j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.gram_form_eq_quadratic_of_sum j (k j) b hpj hyb) / D.x (D.gram_form_eq_quadratic_of_sum j (k j) b hpj hyb) = paired_coordinate_locus_1 j :=
      D.normalized_polynomial_log_derivative hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (paired_coordinate_locus_1 j) := hA.trans_le hle
    refine ⟨D.gram_form_eq_quadratic_of_sum j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end Data_1

end w_arith.ExtensionMatrices.PolynomialHeight
