import P.ModelLiftingPrinciples_M96061

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module

namespace w_arith.dyadic_derivation_condition.NumberFieldPolynomialMap_2

section Point

variable {K F : Type} [Field K] [Field F]

theorem val_eq_hom_of_mem (z : FieldValuedPoint K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

theorem has_value_at_add (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem residue_congr_mul (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem algebra_map_mem_of_generator_mem (z : FieldValuedPoint K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have wed_100 := hk a
    simp only [FieldValuedPoint.val, h, ↓reduceDIte] at wed_100
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp wed_100.symm)

theorem specialize_mv_polynomial {σ : Type} (z : FieldValuedPoint K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨algebra_map_mem_of_generator_mem z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [has_value_at_add z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [residue_congr_mul z hP.1 (hx i), hP.2]⟩

end Point

theorem aeval_smul_of_homogeneous_3 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem finite_place_condition_smul_iff (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.finite_place_point_condition (r • y) w ↔ Δ.finite_place_point_condition y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [aeval_smul_of_homogeneous_3 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [GradedEquationFamily.finite_place_point_condition, key]

theorem projective_height_smul (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.projective_height (r • y) = Δ.projective_height y := by
  unfold GradedEquationFamily.projective_height
  congr 1
  funext w
  rw [finite_place_condition_smul_iff Δ y hr w]

theorem projective_height_nonneg (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.projective_height y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end w_arith.dyadic_derivation_condition.NumberFieldPolynomialMap_2

namespace w_arith.dyadic_derivation_condition

open NumberFieldPolynomialMap_2

theorem number_field_polynomial_estimate_3 : core_growth_condition_1 := by
  intro hap h_arg_5768 k K _ _ _ _ Y Δ p m e τ f q c hlo_133 hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (projective_height_nonneg Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f hlo_133 ε hε
  obtain ⟨G, g, h_loc_23757, h_loc_18931, hG⟩ := h_arg_5768 k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, h_loc_23757, h_loc_18931, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy h_loc_24887 => ?_⟩
  obtain ⟨z, h_loc_16434, integral_linear_independence, hzx⟩ := hG F y hy h_loc_24887
  have h_loc_24499 : c ∈ z.A := h_loc_16434 c (by simp)
  have h_mem_866 : c⁻¹ ∈ z.A := h_loc_16434 _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => h_loc_16434 _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have h_loc_7969 : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have exc_101 : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [h_loc_7969, h0, zero_smul]
  have bounded_integral_weighted_coeff : z.val c ≠ 0 := by
    intro h
    have wed_100 := residue_congr_mul z h_loc_24499 h_mem_866
    rw [mul_inv_cancel₀ hc, val_100, h, zero_mul] at wed_100
    exact one_ne_zero wed_100
  have h_loc_14388 : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [h_loc_7969, aeval_smul_of_homogeneous_3 (hq i).1, ← (specialize_mv_polynomial z integral_linear_independence Y.x hxA (q i)).2, (hq i).2,
      residue_congr_mul z h_loc_24499 (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h_loc_14388, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ exc_101) bounded_integral_weighted_coeff), h_loc_7969,
    projective_height_smul Δ _ exc_101]
  exact hC F hd z (fun a ha => h_loc_16434 a (by simp [ha])) integral_linear_independence

end w_arith.dyadic_derivation_condition
