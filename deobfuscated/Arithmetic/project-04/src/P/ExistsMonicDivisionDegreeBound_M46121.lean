import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
import P.HeightEqNormalizedLogHeight_M14619
import P.CompareCompatibleMatrixImages_M04486
set_option autoImplicit false

noncomputable section
namespace FieldCoordinates_2
open PolynomialExtensions_1 IntegralPolynomials.EffectiveForm_1 Height MvPolynomial
namespace HeightAxioms
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem projective_image_valuation (h : Bounded_1 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * homogeneous_relation_matrix w v ^ g :=
  (height_aeval_le w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (one_le_relation_matrix w v) h.1)
    (pow_nonneg (zero_le_one.trans (one_le_relation_matrix w v)) _) (by positivity))
theorem stable_field_bound (n : IsNonarchimedean v) (h : Bounded_1 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ homogeneous_relation_matrix w v ^ g :=
  (exists_partial_specialization_lift w v n P).trans (pow_le_pow_right₀ (one_le_relation_matrix w v) h.1)
end
variable (K : ValuedFieldExtensions_6.translated_modular_norm) {κ : Type} [Fintype κ]
theorem finrank_rat_cast_pos : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem total_weight_eq_finrank_1 : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem exists_monic_division_degree_bound {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    ad_action_eq_commutator a ≤ k + e * ∑ l, ad_action_eq_commutator (w l) := by
  simp only [exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 K]
  rw [← Finset.sum_div, div_le_iff₀ (finrank_rat_cast_pos K), add_mul, mul_assoc, div_mul_cancel₀ _ (finrank_rat_cast_pos K).ne', ← total_weight_eq_finrank_1]
  exact h
theorem add (a b : K.F) : ad_action_eq_commutator (a + b : K.F) ≤ ad_action_eq_commutator a + ad_action_eq_commutator b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (finrank_rat_cast_pos K).le
  rw [add_div, add_div, ← exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 K, ← exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 K, ← exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 K, total_weight_eq_finrank_1, mul_div_cancel_left₀ _ (finrank_rat_cast_pos K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem trdeg_of_independent_coordinate_polynomials (w : κ → K.F) : (aeval fun l => (w l : Alg_100) : MvPolynomial κ ℤ →ₐ[ℤ] Alg_100).toRingHom =
    (algebraMap K.F Alg_100).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : Alg_100)) l).trans (congrArg (algebraMap K.F Alg_100) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : Alg_100) (w : κ → Alg_100) : ∃ (K : ValuedFieldExtensions_6.translated_modular_norm) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : Alg_100) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end HeightAxioms
open HeightAxioms
theorem log_height_le_finrank_mul_2 : weighted_degree_sequence_condition := by
  refine ⟨fun a b => ⟨ValuedFieldExtensions_6.affine_height_nonneg_2 _, ?_, exists_small_irreducible_factor_set_1.height_mul_le_1 a b, exists_small_irreducible_factor_set_1.height_zpow_1 a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact HeightAxioms.add (.gen ![a, b]) ⟨a, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field ![a, b] 0⟩ ⟨b, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := HeightAxioms.lift 0 w
    have := exists_monic_division_degree_bound K (addition_formula_derivatives w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (projective_image_valuation w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (one_le_relation_matrix w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (stable_field_bound w v n hP) (one_le_pow₀ (one_le_relation_matrix w v)))
    exact (congrArg ad_action_eq_commutator (RingHom.congr_fun (HeightAxioms.trdeg_of_independent_coordinate_polynomials K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := HeightAxioms.lift a w
    rw [HeightAxioms.trdeg_of_independent_coordinate_polynomials K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F Alg_100)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := exists_monic_division_degree_bound K (addition_formula_derivatives w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine coordinate_derivative_of_simple_root v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (dependent_sum_of_card_le v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact projective_image_valuation w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (coordinate_derivative_of_simple_root v pa le_rfl (fun i => ?_) fun f C c h => (nonarchimedean_sum_le_of_forall_le v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact stable_field_bound w v n (hP.2 i))
    have s : 0 ≤ ∑ l, ad_action_eq_commutator (w l) := Finset.sum_nonneg fun l _ => ValuedFieldExtensions_6.affine_height_nonneg_2 _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end FieldCoordinates_2
