import P.IterateUpperBound_M49271
import P.ResidueCongrMul_M21716

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.ParametricPolynomialPresentation
open AbcStatement_1 (ht)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 projective_coset_condition Alg_102 FinitelyIndexedField)
open w_arith.V.EffectiveForm_1.Field (Sized_1 subgroup_growth_condition)
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, effective_form_bound_mono hb hg, hx⟩

private theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') : bounded_field_coordinates e' r t :=
  let ⟨H, hH, exists_weighted_homogeneous_monic_relation, h_loc_19600, exi_115⟩ := h
  ⟨H, hH, exists_weighted_homogeneous_monic_relation.trans he, h_loc_19600, exi_115⟩

private theorem arithmetic_polynomial_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B}
    {g g' : ℕ} (h : projective_coset_condition g 𝓜) (hg : g ≤ g') : projective_coset_condition g' 𝓜 :=
  ⟨h.1.trans hg, effective_form_bound_mono h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => effective_form_bound_mono (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => effective_form_bound_mono ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => effective_form_bound_mono (h.2.2.2.2 β) hg⟩

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem add_two_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (add_two_sq_le_window hG m)

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact prime_power_window_bounds_1 hG _)

private theorem iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (maj_100 hL.1 hk b).trans (hL.2 b)

private theorem eval_sum_variables_eq_support_sum {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = eval_nested_mv_polynomial c x f := rfl

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_mul_of_reciprocal_bound {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem absolute_value_field_property : differential_product_condition := by
  intro special_linear G G' hL exists_bihomogeneous_coordinates model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_loc_24765 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, adm_100, h_loc_3558, hvs, valuation_transfer_of_weights, hcomplete, hdl, hW, h_le_2620, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB h_loc_24765 hξ
  choose node perm hπ using hfr
  let E : FinitelyIndexedField := FinitelyIndexedField.mk X.K τ y hS.indep
  have h_loc_19881 : EffectiveForm_1.Pol_100.integral_subfield_condition_1 G := exists_bihomogeneous_coordinates.1
  have exists_bounded_rational_representation : EffectiveForm_1.Pol_100.is_adapted_family G := exists_bihomogeneous_coordinates.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let h_loc_115 : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let h_loc_6843 : Finset X.K := Finset.univ.image fun β => der_108 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_loc_115 ∪ h_loc_6843
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => maj_100 hG hk g
  have lie_103 := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at lie_103 hN1
  have hinv : Alg_102 (G (G g)) y (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹ := by
    refine (exists_bounded_rational_representation E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, bounded_of_variable_or_constant _, adm_100.2.1, by rw [eval_sum_variables_eq_support_sum]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact alg_111 (hS.size.1 j) (prime_power_window_bounds_1 hG g)
      · exact alg_111 (hS.size.2.2 i) (prime_power_window_bounds_1 hG g)
    · rw [eval_sum_variables_eq_support_sum, eval_sum_variables_eq_support_sum, map_one, mul_inv_cancel₀ hdl]
  have h_loc_2086 : ∀ β, Alg_102 (G^[3] g) y (der_108 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.normalized_coordinate_ratio (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases jacobian_permute_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact alg_111 (h_loc_19881 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : der_108 X.D (ξ β) = -(v (𝓜.normalized_coordinate_ratio (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (h_loc_19881 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (h_loc_19881 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, Alg_102 (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, h_loc_115, h_loc_6843, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact alg_111 (hS.size.1 j) lie_103
    · exact alg_111 (hS.size.2.2 i) lie_103
    · exact alg_111 h_loc_3558 hN1
    · exact alg_111 hinv (by simpa using hN2)
    · exact alg_111 (hvs f) hN1
    · exact alg_111 (h_loc_24765 p.1 p.2) lie_103
    · exact h_loc_2086 β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : h_loc_115.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : h_loc_6843.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_loc_115) h_loc_6843
    have finite_index_system_data := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) h_loc_115
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := adm_100.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (prime_power_window_bounds_1 hG g)) (hsg.trans (prime_power_window_bounds_1 hG g))
    have h_le_7478 := prime_power_window_bounds_1 hG g
    have hsq := add_two_sq_le_window hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_loc_115 ∪ h_loc_6843).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (iterate_le_lift hL (by norm_num) g),
    fun x hx => alg_111 (hsize x hx) (iterate_le_lift hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_loc_7048 h_le_3681 a b hsum
  have h_le_5052 : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast prime_power_window_bounds_1 hG g₁
  have prime_bound_le : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have prime_measure_eq_3 : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right h_le_5052 prime_bound_le.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (witt_constraint_polynomials c) (G g₁) δ C hs valuation_transfer_of_weights hcomplete
    (arithmetic_polynomial_mono adm_100 (hG.1 hg₁)) prime_measure_eq_3 (hC.trans h_le_5052)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (G g₁ + g₂) r (by omega) hr'
  have h_loc_15676 : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := add_two_sq_le_window hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := prime_power_window_bounds_1 hG g₂
      nlinarith
    have h3 := iterate_le_lift hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have h_lt_505 : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have h_le_3600 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_15676) h_lt_505.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have theta_pos_1 : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have h_loc_24839 : (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have wed_100 : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have h_loc_14464 : ∀ β, der_108 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, h_loc_6843])
  obtain ⟨h_mem_2317, h_arg_10916⟩ := place_eval_nested z c X.T hc hT 𝓜.dl
  have h_loc_17790 : eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_arg_10916]
    intro h0
    have h1 := residue_congr_mul z h_mem_2317 h_loc_24839
    rw [mul_inv_cancel₀ hdl, val_100, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_exists_135 : graded_configuration_bound (witt_constraint_polynomials c) (z.val ∘ c) := by
    intro f hf
    rw [← (place_aeval z c hc f).2, (RingHom.mem_ker).1 hf, place_val_zero]
  have hW' : eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eval_nested_mem z c X.T hc hT ϑ theta_pos_1 𝓜.W).2, hW, place_val_zero]
  have h_loc_19880 : ∀ f, eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_arg_10916, ← (eval_nested_mem z c X.T hc hT ϑ theta_pos_1 (𝓜.el f)).2, ← h_le_2620 f, Function.comp_apply,
      residue_congr_mul z h_mem_2317 (wed_100 f)]
  have hj : ∀ β, (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = z.val (der_108 X.D (ξ β)) ∨
      (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = -z.val (der_108 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases jacobian_permute_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← residue_congr_mul z (wed_100 _) (h_loc_14464 β), h1, val_100]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_flip_signs z (h_loc_14464 β), ← residue_congr_mul z (wed_100 _) (neg_mem (h_loc_14464 β)), h1, val_100]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have h_loc_12362 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := fun p β => hw p.1 β
  have h_loc_10287 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := fun p β => hw p.1 β
  have h_exists_120 : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : adelic_height (fun β => (z.val (v (𝓜.normalized_coordinate_ratio β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold adelic_height
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [h_loc_12362]
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [h_loc_10287]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_exists_120 p (b p)).1 h1) h2
      · exact absurd ((h_exists_120 p (b p)).2 h2) h1
      · rfl
  have h_le_3117 := ((special_linear F).2 (G' g₂))
  have h_le_2929 : number_field_bound (G (G g₁ + g₂)) F ≤ ρ * J :=
    (((special_linear F).2 (G (G g₁ + g₂))).2.2 (G' g₂) h_loc_15676).trans
      (le_mul_of_reciprocal_bound h_lt_505.le (by linarith [h_le_3117.1]) h_le_3600 (by rw [← h_le_3117.2.1]; exact hdisc))
  have hrel := hF' F J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) h_le_2929 h_exists_135
    (fun j => le_mul_of_reciprocal_bound h_lt_505.le (ht_nonneg_of_number_field _) h_le_3600 (h_loc_7048 j)) (h_le_3681 _ (by simp [𝒢, A₃]))
    (fun f => h_le_3681 _ (by simp [𝒢, A₄])) h_loc_17790 hW' h_loc_19880 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine arithmetic_tuple_bound_mono hrel (he.trans ?_)
  have h2 := iterate_le_lift hL (k := 2) (by norm_num) g₁
  simpa using h2

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
