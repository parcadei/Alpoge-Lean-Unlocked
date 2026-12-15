module
public import P.EliminationPolynomialAtNone_M03344
public import P.HeightAlgebraMap_M65979
public import P.ArithmeticPointMono_M56047

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1
open Fintype (card)

namespace polynomial_relation_of_bound_and_vanishing

theorem linear_product_le_cubic {e M S L : ℝ} (first_period_eq : 0 ≤ M) (hM : M + 2 ≤ e) (h_lt_325 : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL h_lt_325 (by linarith)
  have h_loc_14487 : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have height_bound_prod : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg first_period_eq h_lt_325)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right h_loc_14487 (by linarith)

theorem ht_nonneg_of_number_field {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_nat_cast_le_log {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), Corollaries_1.height_algebra_map]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem add_two_le_integrality_degree (M g : ℕ) : M + 2 ≤ w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end polynomial_relation_of_bound_and_vanishing

open polynomial_relation_of_bound_and_vanishing in
theorem polynomial_vanishing : polynomial_relation_of_bound_and_vanishing := by
  classical
  intro h_loc_9143 scaled_root_bound γ ι κ F _ _ _ _ _ M g Y c hM hY hme_100
  obtain ⟨y, n, P, hy, hl⟩ := h_loc_9143 γ ι κ F M g Y c hM hY hme_100
  have intertwine_transformed_operator := add_two_le_integrality_degree M g
  set e := w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g
  have exists_weighted_homogeneous_monic_relation : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, eva_108, exi_115⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) eva_108 exi_115)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (exists_weighted_homogeneous_monic_relation l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.IntegralFieldTowers.finrank_adjoin_le_prod_degrees _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (exists_weighted_homogeneous_monic_relation l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (exists_weighted_homogeneous_monic_relation l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have com_102 : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _
  have hle_124 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have h_le_4297 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast intertwine_transformed_operator
  have h_le_4222 := linear_product_le_cubic (Nat.cast_nonneg M) hM2 hle_124 h_le_4297 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, eva_108, exi_115⟩⟩ := hl l
    · have h_le_1280 : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [h_le_1280]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := ht_nat_cast_le_log hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have is_unit_of_matrix_base_change : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) eva_108
      rw [← is_unit_of_matrix_base_change] at hne'
      have h_loc_15145 : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact exi_115
      rw [← is_unit_of_matrix_base_change] at h_loc_15145
      have hb := scaled_root_bound (γ ⊕ ι) K e (P l) c' (z l) hPb hne' h_loc_15145
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Corollaries_1.height_algebra_map]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => ht_nat_cast_le_log (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := h_le_4222
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((com_102 (Y i)).trans (hy i)).trans (map_zero _).symm

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
