import P.EvalWeightedHomogeneousScale_M62457
import P.ExistsAuxiliaryOfOrbitApproximation_M12172
import P.HomogeneousRelationOfDenseMultiples_M04686

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K

section
open ComplexArithmetic.K.AdjointGeneratingTriple Matrix

variable {g M q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

private theorem Wei_100.period_function_neg (h : Wei_100 M Ω q F) : Wei_100 M Ω q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.integral_of_derivation_valuation_bounds
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, scale_estimate_neg, Prod.fst_neg, valuation_estimate_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.period (-l)) _, show (M : ℝ) • exists_kernel_vector_or_bounded_multiplier (-l) = -((M : ℝ) • exists_kernel_vector_or_bounded_multiplier l) by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]]
    simp only [trdeg_of_independent_coordinate_polynomials, neg_add, sym_neg_left, sym_skew _ (-a), ← sym_skew]

private theorem Wei_100.vanish_int_smul_of_nat_smul (h_mem_2487 : Adj_101 Ω) (hM : Even M) (M₀ : M ≠ 0) (h : Wei_100 M Ω q F) (q₀ : q ≠ 0)
    {a : V (Fin g)} (zero : ∀ n : ℕ, F (n • a) = 0) (n : ℤ) : F (n • a) = 0 := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using zero n
  let J := ((q + q + (q + q)) * M ^ 2) ^ g
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero h_mem_2487 hM M₀ ((J + n) • -a - J • a))
  have k := (h.weighted_frame_shifted_product h_mem_2487 (mul_one q ▸ (weighted_frame_generic_point h_mem_2487 hM b).pow q) (J • a)).vanish_nsmul_of_initial_vanishing h_mem_2487 hM M₀
    (by omega) (a := -a) (fun i hi => by
      rw [smul_neg, neg_add_eq_sub, ← sub_nsmul a hi.le |>.trans (sub_eq_add_neg _ _).symm, zero, zero_mul]) (J + n)
  have e : (J + n) • -a + J • a = -(n : ℤ) • a := by
    rw [add_smul, neg_smul, natCast_zsmul, smul_neg, smul_neg]
    abel
  exact e ▸ (mul_eq_zero.1 k).resolve_right (pow_ne_zero q hb)

private theorem exists_compatible_projection_of_cut (h_mem_2487 : Adj_101 Ω) (hM : Even M) (M₀ : M ≠ 0) (q₀ : q ≠ 0) {H : AddSubgroup (V (Fin g))}
    (cut : ∀ y, (∀ F x, Wei_100 M Ω q F → (∀ h ∈ H, F (x + h) = 0) → F (x + y) = 0) → y ∈ H) :
    ∃ (p : _) (δ : ℕ), CompatibleSelfAdjointProjection Ω p ∧ δ ≠ 0 ∧ (∀ x, p x ∈ H) ∧
      ∀ x ∈ H, ∃ l, δ • (x - p x) = (M : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
  have q₁ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₀ := mul_ne_zero q₀ M₀
  let H' := H.comap (DistribSMul.toAddMonoidHom _ ((q : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * q : ℝ) • a ∈ H' ↔ a ∈ H := by
    change ((q : ℝ)⁻¹ * 2⁻¹) • (2 * q : ℝ) • a ∈ H ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero q₁)]
  obtain ⟨p, hp, range, index⟩ := finite_matrix_identity g (2 * (q * M)) Ω H' {G | Wei_100 _ Ω 1 G ∧ ∀ x ∈ H', G x = 0}
    h_mem_2487 (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy => cut _ fun F x hF z => by
        obtain ⟨u, u₀, hu⟩ := (Wei_100.eval_weighted_homogeneous_scale (r := q) (sq q ▸ hF.pow q) q₀).exists_derivative_of_vanishing h_mem_2487 (hM.mul_left q) N₀
          ((q : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ q₁, smul_smul (q : ℝ)⁻¹ 2⁻¹, Pi.pow_apply] at hu
        exact pow_eq_zero_iff q₀ |>.1 (eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left ((pow_eq_zero_iff q₀).2 (z _ ha)) _⟩))⟩
  refine ⟨p, _, hp, (polynomial_level_bound g (2 * (q * M)) ^ 2).factorial_ne_zero, fun x => ?_, fun x hx => ?_⟩
  · rw [← mem, ← map_smul]
    exact range _
  · refine (index _ ((mem x).2 hx)).imp fun l hl => smul_right_injective _ (mul_ne_zero two_ne_zero q₁) ?_
    rw [map_smul, ← smul_sub, smul_comm, Nat.cast_mul, Nat.cast_mul, ← mul_assoc _ (q : ℝ),
      mul_smul _ (M : ℝ)] at hl
    exact hl

end

private def translation_subgroup {C : Type} [AddCommGroup C] (Z : Set C) (b : C) : AddSubgroup C where
  carrier := {y | ∀ c, (∀ n : ℤ, c + n • b ∈ Z) → c + y ∈ Z ∧ c - y ∈ Z}
  zero_mem' c h := by simpa using h 0
  neg_mem' {y} hy c h := by simpa [sub_eq_add_neg] using (hy c h).symm
  add_mem' {y y'} hy hy' c h := by
    have k (n : ℤ) := hy (c + n • b) fun m => by simpa only [add_assoc, ← add_smul] using h (n + m)
    rw [← add_assoc, ← sub_sub]
    exact ⟨(hy' _ fun n => add_right_comm c _ y ▸ (k n).1).1, (hy' _ fun n => add_sub_right_comm c _ y ▸ (k n).2).2⟩

theorem weighted_frame_common_zero_condition {g M q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Adj_101 Ω) (hM : Even M) (M₀ : M ≠ 0)
    {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, Wei_100 M Ω q F) (q₀ : q ≠ 0) (ne : ∃ F ∈ S, F ≠ 0) {a : V (Fin g)}
    (zero : ∀ F ∈ S, ∀ n : ℕ, F (n • a) = 0) {C : Type} [AddCommGroup C] {j : V (Fin g) →+ C}
    (exists_theta_mem_mul_with_smul_identity : Function.Surjective j) (period : ∀ l, j ((M : ℝ) • exists_kernel_vector_or_bounded_multiplier l) = 0) {Z : Set C}
    (int_109 : ∀ x, j x ∈ Z ↔ ∀ F ∈ S, F x = 0) : ∃ (p : _) (δ : ℕ), CompatibleSelfAdjointProjection Ω p ∧ p ≠ LinearMap.id ∧ δ ≠ 0 ∧
      (∀ l, ∃ l', δ • p (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l') ∧ (∃ x, δ • j a = j (p x)) ∧
      ∀ u : C ≃+ C, u (j a) = j a → (∀ y, u y ∈ Z ↔ y ∈ Z) → ∀ x, ∃ x', u (j (p x)) = j (p x') := by
  obtain ⟨p, δ, hp, δ₀, range, index⟩ := exists_compatible_projection_of_cut h_mem_2487 hM M₀ q₀ (H := (translation_subgroup Z (j a)).comap j)
    fun y hy c hc => by
      obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity c
      rw [← map_add, ← map_sub, int_109, int_109]
      refine ⟨fun F hF => hy F x (hS F hF) fun h hh => (int_109 _).1 (map_add j x h ▸ (hh _ hc).1) F hF, fun F hF => ?_⟩
      have k := hy _ (-x) (hS F hF).period_function_neg fun h hh => by
        rw [neg_add, neg_neg, ← sub_eq_add_neg]
        exact (int_109 _).1 (map_sub j x h ▸ (hh _ hc).2) F hF
      rwa [neg_add, neg_neg, ← sub_eq_add_neg] at k
  have h_loc_7186 {y} (hy : j y ∈ translation_subgroup Z (j a)) : δ • j y = j (p (δ • y)) := by
    obtain ⟨l, hl⟩ := index y hy
    rw [← sub_eq_zero, map_nsmul, map_nsmul, ← smul_sub, ← map_sub, ← map_nsmul, hl, period]
  refine ⟨p, δ, hp, ?_, δ₀, fun l => ?_, ⟨_, h_loc_7186 fun c h => ?_⟩, fun u transform_germ_index h_loc_7679 x => ?_⟩
  · rintro rfl
    obtain ⟨F, hF, F₀⟩ := ne
    refine F₀ (funext fun x => (int_109 x).1 ?_ F hF)
    refine zero_add (j x) ▸ (range x 0 fun n => ?_).1
    rw [zero_add, ← map_zsmul, int_109]
    exact fun G hG => (hS G hG).vanish_int_smul_of_nat_smul h_mem_2487 hM M₀ q₀ (zero G hG) n
  · obtain ⟨l', hl⟩ := index ((M : ℝ) • exists_kernel_vector_or_bounded_multiplier l) (by rw [AddSubgroup.mem_comap, period]; exact zero_mem _)
    rw [map_smul, ← smul_sub, smul_comm] at hl
    refine ⟨(δ : ℤ) • l + (-1 : ℤ) • l', ?_⟩
    rw [AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1, AdjointGeneratingTriple.period_pair_smul_1, ← smul_right_injective _ (Nat.cast_ne_zero.2 M₀) hl]
    simp [smul_sub, Nat.cast_smul_eq_nsmul]
  · simpa [sub_eq_add_neg] using And.intro (h 1) (h (-1))
  · obtain ⟨y, hy⟩ := exists_theta_mem_mul_with_smul_identity (u (j (p ((δ : ℝ)⁻¹ • x))))
    refine ⟨δ • y, .trans ?_ (h_loc_7186 fun c h => ?_)⟩
    · rw [hy, ← map_nsmul, ← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_inv_smul₀ (Nat.cast_ne_zero.2 δ₀)]
    · obtain ⟨c, rfl⟩ := u.surjective c
      rw [hy, ← map_add, ← map_sub, h_loc_7679, h_loc_7679]
      exact range _ c fun n => (h_loc_7679 _).1 (by rw [map_add, map_zsmul, transform_germ_index]; exact h n)

end NumberFieldEmbeddings_1
