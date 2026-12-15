module
public import P.TotalDegreePderivLeOfLeSucc_M60914
public import P.TranscendenceBasisBotIff_M60015

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.rational_shadow_condition w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.degree_bound_le_of_le_genus w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.DifferentialCoordinateSystem

section analytic_image_condition_3
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (arithmetic_analytic_parametrization_base_change : γ → k)

def extended_index_polynomial (scaled_product_le : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change scaled_product_le I l) fun I' => auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I'

def indexed_minor_polynomial (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem eval_two_option_equiv_left_eq_aeval_1 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (exi_109 t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, exi_109]
    | some i => simp [optionEquivLeft_X_some, exi_109]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem eval_two_option_equiv_left_eq_aeval (ϑ : prime_local_ring k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (exi_109 coordinate_polynomial_family_1 ϑ) p := by
  have is_unit_of_matrix_base_change : algebraMap (MvPolynomial (Fin s) k) (prime_local_ring k s) = (aeval coordinate_polynomial_family_1).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [coordinate_polynomial_family_1])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (prime_local_ring k s)]
  rw [Polynomial.aeval_def, is_unit_of_matrix_base_change, eval_two_option_equiv_left_eq_aeval_1]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem map_option_equiv_rename (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst arithmetic_analytic_parametrization_base_change h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem option_substitution_monic : (optionEquivLeft k (Fin s) (subst arithmetic_analytic_parametrization_base_change 𝒮.W)).Monic := by
  rw [map_option_equiv_rename]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem nat_degree_subst_base_change_le : (optionEquivLeft k (Fin s) (subst arithmetic_analytic_parametrization_base_change 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [map_option_equiv_rename]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem algebraic_independent_coordinate_family : AlgebraicIndependent k (coordinate_polynomial_family_1 : Fin s → prime_local_ring k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (prime_local_ring k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (prime_local_ring k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (prime_local_ring k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (prime_local_ring k s)) ∘ X = coordinate_polynomial_family_1 := by
    funext i
    simp [coordinate_polynomial_family_1]
  rwa [he] at h

theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ power_growth_bound a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem mul_growth_bound_le {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') (g : ℕ) : g * G (power_growth_bound a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (le_majorant_of_le_pow_1 hF _).1
  have h1 : power_growth_bound a g ≤ G g := hF.2 g
  have h2 : G (power_growth_bound a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (le_majorant_of_le_pow_1 hF g).1.trans (le_majorant_of_le_pow_1 hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (le_majorant_of_le_pow_1 hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (power_growth_bound a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem bivariate_total_degree_map_le {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem fg_top_of_fg_1 {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end analytic_image_condition_3

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (arithmetic_analytic_parametrization_base_change : γ → k)

theorem derivation_bound_of_integral_basis {a : ℕ} {G : ℕ → ℕ} (h_loc_12608 : integral_basis_condition_1 a G) (hLog : FieldExtensionData.contraction_absolute_valuation_condition)
    (h_loc_6143 : FieldExtensionData.valuation_compatibility_with_absolute_values) (h_arg_3723 : FieldExtensionData.absolute_value_valuation_condition_1) (h_loc_8475 : derivation_evaluation_chain_rule_1)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.Pol_100 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : prime_local_ring k s)
    (hW : aeval (exi_109 coordinate_polynomial_family_1 ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (power_growth_bound a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (power_growth_bound a g)) ∧
      q.eval₂ (aeval fun i => aeval (exi_109 coordinate_polynomial_family_1 ϑ) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l (some i)) /
          aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)).toRingHom
        (aeval (exi_109 coordinate_polynomial_family_1 ϑ) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l none) /
          aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)) = 0 := by
  set pt := exi_109 coordinate_polynomial_family_1 ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → prime_local_ring k s :=
    fun o => aeval pt (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l o) / aeval pt (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) with hf
  have hsa : s ≤ a := by omega
  have h_ne_zero_699 : subst arithmetic_analytic_parametrization_base_change 𝒮.W ≠ 0 := by
    intro h0
    have := (option_substitution_monic 𝒮 arithmetic_analytic_parametrization_base_change).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have exists_weighted_homogeneous_monic_relation := fun I' => substitution_degree_and_growth_bound 𝒮 arithmetic_analytic_parametrization_base_change hg hs ha (fun x => D (arithmetic_analytic_parametrization_base_change x)) I' l
  have hP : aeval pt (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ≠ 0 := by
    intro h0; apply hd; simp [indexed_minor_polynomial, h0]
  have hnum : ∀ o, (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l o).totalDegree ≤ power_growth_bound a g ∧
      aeval pt (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) * f o = aeval pt (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (exists_weighted_homogeneous_monic_relation I).2.2
    | some I' => exact (exists_weighted_homogeneous_monic_relation I').2.1
  have h_loc_12721 : (f ∘ some) = fun I' => aeval pt (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') / aeval pt (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) := by
    funext I'
    simp only [Function.comp, hf, extended_index_polynomial, indexed_minor_polynomial, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := generic_point_of_substituted_equation 𝒮 arithmetic_analytic_parametrization_base_change hLog h_loc_6143 h_arg_3723 h_loc_8475 hfg D ϑ hW I hd l
  obtain ⟨q, hq, h_loc_3709, hqc, h_loc_5649⟩ := h_loc_12608 (power_growth_bound a g) s k (prime_local_ring k s) (Fin s → σ ⊕ Fin r) pt (subst arithmetic_analytic_parametrization_base_change 𝒮.W)
    (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l) f hsa h_ne_zero_699 (exists_weighted_homogeneous_monic_relation I).1 hW (exists_weighted_homogeneous_monic_relation I).2.1 hd hnum
    (algebraic_independent_coordinate_family (k := k)) (by rw [h_loc_12721]; exact hint)
  exact ⟨q, hq, h_loc_3709, hqc, h_loc_5649⟩

theorem siegel_bound_of_integral_basis {a : ℕ} {G G' : ℕ → ℕ} (h_loc_22189 : SiegelGeneratorStep a G G') (h_loc_12608 : integral_basis_condition_1 a G)
    (hLog : FieldExtensionData.contraction_absolute_valuation_condition) (h_loc_6143 : FieldExtensionData.valuation_compatibility_with_absolute_values) (h_arg_3723 : FieldExtensionData.absolute_value_valuation_condition_1)
    (h_loc_8475 : derivation_evaluation_chain_rule_1) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.Pol_100 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : prime_local_ring k s,
        aeval (exi_109 coordinate_polynomial_family_1 ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0 → aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (exi_109 coordinate_polynomial_family_1 ϑ) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l (some i)) /
            aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)).toRingHom
          (aeval (exi_109 coordinate_polynomial_family_1 ϑ) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (fun x => D (arithmetic_analytic_parametrization_base_change x)) I l none) /
            aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)) = 0 := by
  classical
  set analytic_shift_condition := optionEquivLeft k (Fin s) (subst arithmetic_analytic_parametrization_base_change 𝒮.W)
  set roots := (analytic_shift_condition.map (algebraMap (MvPolynomial (Fin s) k) (prime_local_ring k s))).roots.toFinset
  have eva_108 : analytic_shift_condition.map (algebraMap (MvPolynomial (Fin s) k) (prime_local_ring k s)) ≠ 0 :=
    ((option_substitution_monic 𝒮 arithmetic_analytic_parametrization_base_change).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (exi_109 coordinate_polynomial_family_1 ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots eva_108, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, eval_two_option_equiv_left_eq_aeval]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((nat_degree_subst_base_change_le 𝒮 arithmetic_analytic_parametrization_base_change).trans hg.2.1.1)))
  let good : prime_local_ring k s → Prop := fun ϑ =>
    aeval (exi_109 coordinate_polynomial_family_1 ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0 ∧ aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0
  let reconstruction_operator : prime_local_ring k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (derivation_bound_of_integral_basis 𝒮 arithmetic_analytic_parametrization_base_change h_loc_12608 hLog h_loc_6143 h_arg_3723 h_loc_8475 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (reconstruction_operator ϑ).Monic ∧ (reconstruction_operator ϑ).natDegree ≤ G (power_growth_bound a g) ∧
      ∀ n, ((reconstruction_operator ϑ).coeff n).totalDegree ≤ G (power_growth_bound a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (derivation_bound_of_integral_basis 𝒮 arithmetic_analytic_parametrization_base_change h_loc_12608 hLog h_loc_6143 h_arg_3723 h_loc_8475 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [reconstruction_operator, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [reconstruction_operator, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, reconstruction_operator ϑ
  have h_monic_37 : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (power_growth_bound a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (mul_growth_bound_le h_loc_22189 g)
  have h_le_480 : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have h_le_1920 : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (total_degree_coeff_prod_le_2 roots reconstruction_operator (fun _ => G (power_growth_bound a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨h_monic_31, h_loc_10099⟩ := monic_mul_pow_of_nat_degree_le h_monic_37 h_le_480
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), h_monic_31, h_loc_10099,
    total_degree_coeff_mul_pow_le h_le_1920 _, fun ϑ hW hd => ?_⟩
  have hlo_168 : good ϑ := ⟨hW, hd⟩
  have scaled_root_bound : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero scaled_root_bound ?_) _
  have := Classical.choose_spec
    (derivation_bound_of_integral_basis 𝒮 arithmetic_analytic_parametrization_base_change h_loc_12608 hLog h_loc_6143 h_arg_3723 h_loc_8475 hfg D hg hs ha ϑ hlo_168.1 I hlo_168.2 l)
  simp only [reconstruction_operator, dite_eq_left hlo_168]
  exact this.2.2.2

end Relation

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition

namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses coefficient_descent_condition
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.rational_shadow_condition w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.degree_bound_le_of_le_genus w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.DifferentialCoordinateSystem

theorem intermediate_field_polynomial_condition_26 : intermediate_field_polynomial_condition_75 := by
  intro hLog h_loc_6143 h_arg_3723 h_loc_8475 h_arg_2286 a G G' h_loc_22189 h_loc_12608 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set arithmetic_analytic_parametrization_base_change : γ → κ := fun x => ⟨c x, hc x⟩ with h_loc_24255
  set scaled_product_le : γ → κ := fun x => D (arithmetic_analytic_parametrization_base_change x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := fg_top_of_fg_1 hκ
  choose Q h_monic_31 h_loc_10099 one_sub_commutes_ad hQe using
    fun I l => siegel_bound_of_integral_basis 𝒮 arithmetic_analytic_parametrization_base_change h_loc_22189 h_loc_12608 hLog h_loc_6143 h_arg_3723 h_loc_8475 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (bivariate_total_degree_map_le _ _).trans (one_sub_commutes_ad I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y stable_subspace_of_commuting_span v wed_100 l
  have he : ∀ h, eval_polynomial_mv_polynomial c' t ϑ h = aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change h) := fun h => eval_rename_option arithmetic_analytic_parametrization_base_change t ϑ h
  have hB : eval_polynomial_mv_polynomial c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
  have hA : ∀ l', eval_polynomial_mv_polynomial c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
  have hP : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ≠ 0 := by
    simp only [auxiliary_option_poly, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have h_loc_8800 : ∀ I', 𝒮.row_100 c' t ϑ I' * aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ s = aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') :=
    fun I' => auxiliary_option_eval_formula 𝒮 arithmetic_analytic_parametrization_base_change t ϑ hP I'
  have hμ : aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0 := by
    rw [← h_loc_8800 I]
    exact mul_ne_zero stable_subspace_of_commuting_span (pow_ne_zero _ hP)
  have hd : aeval (exi_109 t ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0 := by
    simp only [indexed_minor_polynomial, map_mul]
    exact mul_ne_zero hP hμ
  have h_ne_zero_17 : v l = aeval (exi_109 t ϑ) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change scaled_product_le I l none) / aeval (exi_109 t ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) :=
    eq_div_of_mul_eq hd (extended_substitution_of_auxiliary_root 𝒮 arithmetic_analytic_parametrization_base_change t ϑ scaled_product_le hP I y wed_100 l)
  have h_loc_12721 : (fun I' => 𝒮.row_100 c' t ϑ I' / 𝒮.row_100 c' t ϑ I) =
      fun I' => aeval (exi_109 t ϑ) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change scaled_product_le I l (some I')) / aeval (exi_109 t ϑ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) := by
    funext I'
    simp only [extended_index_polynomial, indexed_minor_polynomial, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← h_loc_8800 I', ← h_loc_8800 I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I * cyc_100 (Q I l) (G' g) (G' g) (extended_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change scaled_product_le I l) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst arithmetic_analytic_parametrization_base_change 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [eval_two_option_equiv_left_eq_aeval] at hθ ⊢
    by_cases h0 : aeval (exi_109 coordinate_polynomial_family_1 θ) (indexed_minor_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, map_cyclotomic_size_bound _ (Q I l) _ _ (h_loc_10099 I l).le (one_sub_commutes_ad I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := h_arg_2286 κ s _ _ (option_substitution_monic 𝒮 arithmetic_analytic_parametrization_base_change) hgen S' t ϑ
    (by rw [eval_two_option_equiv_left_eq_aeval_1, ← he]; exact hreg.1)
  rw [eval_two_option_equiv_left_eq_aeval_1, hF, map_mul, map_cyclotomic_size_bound _ (Q I l) _ _ (h_loc_10099 I l).le (one_sub_commutes_ad I l) _ _ hd] at hspec
  have house_zero_2 := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [eval_monic_eq_pow_add_sum_1 _ (h_monic_31 I l) (h_loc_10099 I l), ← h_loc_12721, ← h_ne_zero_17] at house_zero_2
  simpa [MvPolynomial.aeval_map_algebraMap] using house_zero_2

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
