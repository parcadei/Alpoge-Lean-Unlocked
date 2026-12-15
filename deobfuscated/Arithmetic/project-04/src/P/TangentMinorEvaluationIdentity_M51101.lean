import P.ModelLiftingPrinciples_M91906
import P.ExistsLipschitzRemainder_M18897

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialFieldGenerators

open w_arith.Hyperbolic_1.PolynomialFieldGenerators

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} [Algebra k ℂ]

section ValuationExtensionAxioms

variable {M : ℕ} {Z : SeparatingFormFamily n} {num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)}
  {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) k)}

theorem generic_point_tangent_minor (hnum : ∀ i, num i = complexify_polynomial (S i)) {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension)
    (i : Fin (M + 1)) : eval_at_generic_point p (S i) = eval p.1 Z.scaled_ball_mean_le_integral * Z.tangent_minor_cross_identity num 1 p i := by
  have h : Z.tangent_minor_cross_identity num 1 p i = eval_at_generic_point p (S i) / eval p.1 Z.scaled_ball_mean_le_integral := by
    simp only [SeparatingFormFamily.tangent_minor_cross_identity, pow_one, hnum, eval_eq_nested_eval_1]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem tangent_minor_evaluation_identity (hnum : ∀ i, num i = complexify_polynomial (S i)) {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension)
    {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    eval_at_generic_point p (aeval S P) =
      eval p.1 Z.scaled_ball_mean_le_integral ^ e * eval (Z.tangent_minor_cross_identity num 1 p) (map (algebraMap k ℂ) P) := by
  rw [← eval_eq_generic_eval, algebra_hom_aeval]
  simp only [eval_eq_generic_eval, generic_point_tangent_minor hnum hp, eval_map_algebra_map_eq_aeval_1]
  exact aeval_scaled_algebra_map_of_homogeneous hP _ _

end ValuationExtensionAxioms

theorem polynomial_family_specialization (Y : ProjectiveImageCriterion k K) {V : Set (Space_1 (Y.M + 1))} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}
    {num : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hC : coordinate_locus_condition (k := k) Y.x V)
    (int_109 : invariant_specialization_condition ξ t Δ Z) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k))
    (hnum : ∀ i, num i = complexify_polynomial (S i)) (hS : ∀ i, eval_section_at_point ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k}
    {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1)) k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (h_loc_11024 : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i)))
    (ht : t * aeval Y.x B = aeval Y.x (F (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : Space_1 (Y.M + 1)) (hy : y ∈ V)
    (h_loc_8880 : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) :
    ∃ p ∈ Z.homogeneous_system_of_integral_extension, y = y 0 • Z.tangent_minor_cross_identity num 1 p := by
  rw [eval_map_algebra_map_eq_aeval_1] at h_loc_8880
  have hy0 : y 0 ≠ 0 := fun h => h_loc_8880 (by simp [h])
  have h_ne_zero_416 : aeval y B ≠ 0 := fun h => h_loc_8880 (by simp [h])
  have h_loc_19369 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k :=
    Sum.elim F fun i => X i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := homogeneous_specialization_of_family (Q₁ - Q₂) hG hB1 hC hy (by rw [h_loc_19369]; exact h_loc_11024) h_loc_8880
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : Space_1 n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [h_loc_19369, ← hξ i, mul_div_cancel_right₀ _ h_loc_11024]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [h_loc_19369, ← ht, mul_div_cancel_right₀ _ h_loc_11024]
  have h_loc_18223 : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [h_loc_19369, ← hd, mul_div_cancel_right₀ _ h_loc_11024]
  have com_102 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = eval_section_at_point ξ t P :=
      fun P => by
    rw [aeval_rational_shadow_lift, hwa, hwb]; rfl
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = eval_at_generic_point p P :=
      fun P => by
    rw [aeval_rational_shadow_lift]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := int_109.2.1
  have hD := aeval_ne_zero_of_invariant_specialization int_109
  have ha : eval_at_generic_point p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [com_102, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, exists_ad_nilpotent_eigenvector_of_row_pairings] at h
  have hb' : eval_at_generic_point p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, com_102, aeval_X, h_loc_18223, eval_const_1, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, exists_ad_nilpotent_eigenvector_of_row_pairings, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.scaled_ball_mean_le_integral ≠ 0 := by
    rw [← int_109.eval_constant_at_point]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, eval_at_generic_point p (S i) = eval_at_generic_point p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [h_loc_19369, map_mul, aeval_X, mul_div_cancel_right₀ _ h_loc_11024]
    have h_loc_5655 : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ h_ne_zero_416
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [com_102, map_mul, com_102, aeval_X, hwx, eval_const_1, hS i])
    rwa [exists_ad_nilpotent_eigenvector_of_row_pairings, map_mul, exists_ad_nilpotent_eigenvector_of_row_pairings, aeval_X, h_loc_5655] at h
  refine ⟨p, ?_, ?_⟩
  · change eval_nested_mv_polynomial Z.eqn p = 0 ∧ eval p.1 Z.scaled_ball_mean_le_integral ≠ 0
    exact ⟨by rw [hP, ← eval_eq_nested_eval_1]; exact ha, hdisc⟩
  · funext i
    have hu : Z.tangent_minor_cross_identity num 1 p i = y i / y 0 := by
      simp only [SeparatingFormFamily.tangent_minor_cross_identity, pow_one, hnum, ← eval_eq_nested_eval_1, ← int_109.eval_constant_at_point]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [int_109.eval_constant_at_point])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem invariant_polynomial_specialization (hBD : bombieri_lang_condition_7) (Y : ProjectiveImageCriterion k K) {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}
    {num : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (int_109 : invariant_specialization_condition ξ t Δ Z)
    (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k))
    (hnum : ∀ i, num i = complexify_polynomial (S i)) (hS : ∀ i, eval_section_at_point ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (h_loc_2874 : Wei_100 k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
      ‖eval (Z.tangent_minor_cross_identity num 1 p) (map (algebraMap k ℂ) A)‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity num 1 p) ^ E ≤
      c * ‖eval (Z.tangent_minor_cross_identity num 1 p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ^ j := by
  classical
  let h_loc_7238 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let ControlledFiberMap : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * h_loc_7238 i ^ j)
  have hcons : ∀ i, aeval ξ (h_loc_7238 i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [h_loc_7238]
  have h_loc_20052 : ∀ (z : Space_1 n) i, aeval z (h_loc_7238 i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [h_loc_7238]
  have hdom : ∀ b, Dominates_1 k (fun i => point_value_alg_hom ξ t (G i)) (point_value_alg_hom ξ t (ControlledFiberMap b)) := by
    intro b
    have h := (h_loc_2874 b).height_one_mul_of_valuation_le_one (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, eval_homogeneous_substitution hS hB, point_value_constant, map_pow, hcons]
      ring
    · simp only [ControlledFiberMap, map_mul, map_pow, eval_homogeneous_substitution hS hA, point_value_on_coordinates hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (ControlledFiberMap b) G int_109 (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have h_loc_22085 : aeval p.1 Δ = eval p.1 Z.scaled_ball_mean_le_integral := by rw [int_109.1, eval_map_algebra_map_eq_aeval_1]
  set v := Z.tangent_minor_cross_identity num 1 p
  have h_loc_15404 : ∀ b, eval_at_generic_point p (ControlledFiberMap b) = eval p.1 Z.scaled_ball_mean_le_integral ^ e * eval v (map (algebraMap k ℂ) A) *
      (eval p.1 Z.scaled_ball_mean_le_integral * v b) ^ E := by
    intro b
    simp only [ControlledFiberMap, map_mul, map_pow, tangent_minor_evaluation_identity hnum hp hA, generic_point_tangent_minor hnum hp, v]
  have hlo_121 : ∀ i, eval_at_generic_point p (G i) = eval p.1 Z.scaled_ball_mean_le_integral ^ e * eval v (map (algebraMap k ℂ) B) *
      (eval p.1 Z.scaled_ball_mean_le_integral ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, tangent_minor_evaluation_identity hnum hp hB, eval_generic_point_constant, map_pow, h_loc_20052, h_loc_22085, v]
  obtain ⟨b, -, hbmax⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖v b‖ ^ 2) Finset.univ_nonempty
  have h_loc_18290 : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_loc_16538 : exists_bounded_radical_certificate v ≤ (Y.M + 1 : ℝ) * ‖v b‖ ^ 2 := by
    calc exists_bounded_radical_certificate v ≤ ∑ _i : Fin (Y.M + 1), ‖v b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval v (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval v (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← eval_eq_nested_eval_1, h_loc_15404, hlo_121, exists_bounded_radical_certificate] at h1
  have hX :
      ‖eval p.1 Z.scaled_ball_mean_le_integral ^ e * eval v (map (algebraMap k ℂ) A) * (eval p.1 Z.scaled_ball_mean_le_integral * v b) ^ E‖ ^ 2
      = (‖eval p.1 Z.scaled_ball_mean_le_integral‖ ^ 2) ^ (e + E) * (a * (‖v b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.scaled_ball_mean_le_integral ^ e * eval v (map (algebraMap k ℂ) B) *
      (eval p.1 Z.scaled_ball_mean_le_integral ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.scaled_ball_mean_le_integral‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.scaled_ball_mean_le_integral‖ ^ 2) ^ (e + E) := by
    have := hp.2
    positivity
  have h2 : a * (‖v b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.scaled_ball_mean_le_integral‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + exists_bounded_radical_certificate p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + exists_bounded_radical_certificate p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (norm_cons_one_coord_sq_le p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have h_ne_zero_699 : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| :=
    Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + exists_bounded_radical_certificate p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ h_ne_zero_699)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have h_le_3983 : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + exists_bounded_radical_certificate p.1) ^ j := pow_nonneg (by linarith) _
  calc a * exists_bounded_radical_certificate v ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖v b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_loc_18290 h_loc_16538 E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖v b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + exists_bounded_radical_certificate p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + exists_bounded_radical_certificate p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + exists_bounded_radical_certificate p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end w_arith.Hyperbolic_1.Log_1.PolynomialFieldGenerators

namespace w_arith.Hyperbolic_1.Log_1

open w_arith.Hyperbolic_1.Log_1.PolynomialFieldGenerators w_arith.Hyperbolic_1.PolynomialFieldGenerators in
theorem independence_condition_holds : independence_condition_1 := by
  intro hBD h_loc_3728 k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC h_mem_2460 hm hj hs h_loc_2874
  classical
  obtain ⟨int_109, hnum⟩ := h_mem_2460
  choose S h_arg_13110 hS using hnum
  obtain ⟨e, B, F, hB, hF, h_loc_11024, hz⟩ := exists_common_homogeneous_denominator Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have h_loc_19369 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [h_loc_19369]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := invariant_polynomial_specialization hBD Y int_109 S h_arg_13110 hS h_loc_2874 (hF (.inr 2)) hB1 hsA
  have exists_ad_nilpotent_eigenvector_of_row_pairings := polynomial_family_specialization Y hC int_109 S h_arg_13110 hS hB hF h_loc_11024 (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, h_loc_19369]
    exact mul_ne_zero (mul_ne_zero hs h_loc_11024) h_loc_11024
  obtain ⟨S₀, h₀, hh₀, h_loc_5334⟩ := int_109.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have h_loc_5958 : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀,
    fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by simpa using h)),
    fun p hp hph => h_loc_3728 Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj exists_ad_nilpotent_eigenvector_of_row_pairings hc p hp
      ?_⟩
  have com_102 : point_value_alg_hom ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      point_value_alg_hom ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, eval_homogeneous_substitution hS h_loc_5958, polynomial_eval_eq_metric_eval ξ t S₀, ← h_loc_5334, point_value_constant, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have h_loc_14615 := int_109.generic_eval_eq_of_specialization com_102 hp
  rw [map_mul (eval_at_generic_point p), tangent_minor_evaluation_identity h_arg_13110 hp h_loc_5958, eval_generic_point_constant, map_mul (aeval p.1),
      map_pow (aeval p.1), show aeval p.1 Δ = eval p.1 Z.scaled_ball_mean_le_integral by rw [int_109.1, eval_map_algebra_map_eq_aeval_1],
    ← eval_map_algebra_map_eq_aeval_1 p.1 h₀, map_mul (map (algebraMap k ℂ))] at h_loc_14615
  intro h0
  rw [h0, mul_zero, zero_mul] at h_loc_14615
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph h_loc_14615.symm

end w_arith.Hyperbolic_1.Log_1
