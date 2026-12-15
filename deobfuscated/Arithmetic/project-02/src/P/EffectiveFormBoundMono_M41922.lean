module
public import P.Sized_M66245
import P.ResidueCongrMul_M21716

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V.ParametricPolynomialPresentation
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem lt_prime_power_window (hG : Num_100 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem add_two_sq_le_window (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem maj_100 (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (lt_prime_power_window hG _).le

private theorem triple_apply_le_lift (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (maj_100 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem iterate_twice_le_lift (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (maj_100 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem prime_window_add_le_iterate (hG : Num_100 G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := add_two_sq_le_window hG (G b)
  have h2 := hG.1 h
  have h3 := lt_prime_power_window hG b
  nlinarith

end Bounds

section CommonModulusApproximation_1

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 a P) : Bounded_1 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : height_polynomial_bound a q) : height_polynomial_bound b q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, h0⟩

private theorem arithmetic_polynomial_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ProjectiveImageCriterion γ s Φ B} (hM : projective_coset_condition a 𝓜) : projective_coset_condition b 𝓜 :=
  ⟨hM.1.trans h, effective_form_bound_mono h hM.2.1, height_polynomial_bound_mono h hM.2.2.1,
    fun f => height_polynomial_bound_mono h (hM.2.2.2.1 f), fun β => effective_form_bound_mono h (hM.2.2.2.2 β)⟩

private theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : bounded_field_coordinates a r t) : bounded_field_coordinates b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem aeval_sum_elim_eq_nested {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = eval_nested_mv_polynomial c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end CommonModulusApproximation_1

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem le_mul_of_reciprocal_bound {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (blo_104 : b * x ≤ J) : x ≤ ρ * J := by
  have h_lt_505 : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) h_lt_505) hx,
    mul_le_mul_of_nonneg_left blo_104 h_lt_505]

theorem absolute_value_field_property : differential_product_condition := by
  intro G G' hGG' exists_bihomogeneous_coordinates model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ h_exists_166
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, noe_100, theta_pos_1, wed_100, valuation_transfer_of_weights, hcomplete, hdl, hW, h_le_2620, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ h_exists_166
  choose node perm hπ using hfr
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := lt_prime_power_window hG g
  have hg1 := lt_prime_power_window hG (G g)
  have hg2 := lt_prime_power_window hG (G (G g))
  have h_loc_2086 : ∀ β, der_108 X.D (ξ β) = (v (𝓜.normalized_coordinate_ratio (node β)))⁻¹ ∨
      der_108 X.D (ξ β) = -(v (𝓜.normalized_coordinate_ratio (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases jacobian_permute_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have h_loc_1786 : Alg_102 (G (G g)) y (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹ := by
    refine (exists_bihomogeneous_coordinates.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, bounded_of_variable_or_constant _, noe_100.2.1, by rwa [aeval_sum_elim_eq_nested], ?_⟩
    · rcases l with j | i
      · exact alg_111 hg0.le (hS.size.1 j)
      · exact alg_111 hg0.le (hS.size.2.2 i)
    · rw [aeval_sum_elim_eq_nested, map_one, mul_inv_cancel₀ hdl]
  have h_loc_18172 : ∀ β, Alg_102 (G (G (G g))) y (der_108 X.D (ξ β)) := by
    intro β
    have hi := (exists_bihomogeneous_coordinates.1 E (G g) _ _ (wed_100 (𝓜.normalized_coordinate_ratio (node β))) (wed_100 (𝓜.normalized_coordinate_ratio (node β)))).2.2.2.1
    rcases h_loc_2086 β with h | h <;> rw [h]
    · exact alg_111 hg2.le hi
    · exact (exists_bihomogeneous_coordinates.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => der_108 X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := noe_100.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have bracket_quadratic_form_le := add_two_sq_le_window hG g
    have definable_formula_exists_arrays := add_two_sq_le_window hG (G g)
    have eva_104 := iterate_twice_le_lift hGG' g
    nlinarith
  have height_linear_forms_le : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → Alg_102 a y x → Alg_102 (G' g) y x :=
    fun h hx => alg_111 (h.trans (triple_apply_le_lift hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, Alg_102 (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact height_linear_forms_le (by omega) (hS.size.1 j)
    · exact height_linear_forms_le (by omega) (hS.size.2.2 i)
    · cases t
      · exact height_linear_forms_le (by omega) h_loc_1786
      · exact height_linear_forms_le (by omega) theta_pos_1
    · exact height_linear_forms_le (by omega) (wed_100 f)
    · exact height_linear_forms_le (by omega) (hξ β i)
    · exact height_linear_forms_le le_rfl (h_loc_18172 β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_loc_7048 h_arg_3513 a b hsum =>
    ?_⟩
  have prime_bound_le : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have h_le_422 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (witt_constraint_polynomials c) (G g + g₁) δ C hs valuation_transfer_of_weights hcomplete
    (arithmetic_polynomial_mono (by omega) noe_100) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have h_loc_7538 : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx blo_104 =>
    le_mul_of_reciprocal_bound hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (prime_window_add_le_iterate hG (by omega : g ≤ g₂)).trans (triple_apply_le_lift hGG' g₂)) blo_104
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have h_mem_627 : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have h_lt_65 : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, der_108 X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨h_mem_2317, h_arg_10916⟩ := place_eval_nested z c X.T hc hT 𝓜.dl
  have h_loc_17790 : eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_arg_10916]
    intro h0
    have h1 := residue_congr_mul z h_mem_2317 hinv
    rw [mul_inv_cancel₀ hdl, val_100, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_exists_135 : graded_configuration_bound (witt_constraint_polynomials c) (z.val ∘ c) := by
    intro f hf
    rw [← (place_aeval z c hc f).2, (RingHom.mem_ker).1 hf, place_val_zero]
  have hW' : eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eval_nested_mem z c X.T hc hT ϑ h_mem_627 𝓜.W).2, hW, place_val_zero]
  have h_loc_19880 : ∀ f, eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_arg_10916, ← (eval_nested_mem z c X.T hc hT ϑ h_mem_627 (𝓜.el f)).2, ← h_le_2620 f, Function.comp_apply,
      residue_congr_mul z h_mem_2317 (h_lt_65 f)]
  have hj : ∀ β, (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = z.val (der_108 X.D (ξ β)) ∨
      (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = -z.val (der_108 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases jacobian_permute_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← residue_congr_mul z (h_lt_65 _) (hL β), h1, val_100]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_flip_signs z (hL β), ← residue_congr_mul z (h_lt_65 _) (neg_mem (hL β)), h1, val_100]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = w (z.val (der_108 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have h_loc_12362 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := fun p β => hw p.1 β
  have h_loc_10287 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := fun p β => hw p.1 β
  have h_exists_120 : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : adelic_height (fun β => (z.val (v (𝓜.normalized_coordinate_ratio β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
  refine arithmetic_tuple_bound_mono (he.trans ((prime_window_add_le_iterate hG hg₁).trans (triple_apply_le_lift hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (h_loc_7538 (one_add_log_abs_discr_nonneg F) hdisc) h_exists_135 (fun j => h_loc_7538 (ht_nonneg_of_number_field _) (h_loc_7048 j))
    (h_arg_3513 _ (hm (.inr (.inr (.inl true)))))
    (fun f => h_arg_3513 _ (hm (.inr (.inr (.inr (.inl f)))))) h_loc_17790 hW' h_loc_19880 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end w_arith.V.EffectiveForm_1.Field
