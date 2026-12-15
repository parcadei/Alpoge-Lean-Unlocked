module
public import P.ExistsNormalizedGenericPoint_M75169

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.DifferentialCoordinateSystem
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.rational_shadow_condition

section h_arg_9632

theorem algebraic_independent_bot_iff_rat {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem transcendence_basis_bot_iff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraic_independent_bot_iff_rat]

theorem number_field_tower_base_change {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end h_arg_9632

section DifferentialCoordinateSystem
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (arithmetic_analytic_parametrization_base_change : γ → k)

abbrev prime_local_ring (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def coordinate_polynomial_family_1 : Fin s → prime_local_ring k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem exists_derivation_extension_4 (h_loc_6143 : FieldExtensionData.valuation_compatibility_with_absolute_values) (h_arg_3723 : FieldExtensionData.absolute_value_valuation_condition_1)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := number_field_tower_base_change (G : Set k) hG
  obtain ⟨t, h_le_4013, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset h_le_4013).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← transcendence_basis_bot_iff] at hx
  obtain ⟨part, shear_error_le_max⟩ := h_loc_6143 K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using shear_error_le_max.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := h_arg_3723 k ⊥ K t (↑) ((transcendence_basis_bot_iff _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem nested_polynomial_specialization {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : MonicPolynomialSystem γ' s' (σ' ⊕ Fin r')) (h_loc_8475 : derivation_evaluation_chain_rule_1) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : eval_polynomial_mv_polynomial c t ϑ 𝒯.W = 0) (hW' : eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : eval_polynomial_mv_polynomial c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : eval_polynomial_mv_polynomial c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.extended_substitution c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.exists_geometric_bound_of_generators c t ϑ l) / 𝒯.exists_geometric_bound_of_generators c t ϑ l := by
  unfold MonicPolynomialSystem.extended_substitution MonicPolynomialSystem.exists_geometric_bound_of_generators
  rw [← h_loc_8475 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← h_loc_8475 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem integral_adjoin_change_base {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem derivation_of_finitely_generated_extension (hLog : FieldExtensionData.contraction_absolute_valuation_condition) (h_loc_8475 : derivation_evaluation_chain_rule_1) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (exi_109 t ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') / aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)))
      (aeval (exi_109 t ϑ) (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change (fun g => D (arithmetic_analytic_parametrization_base_change g)) I l) /
        aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)) := by
  classical
  have hP : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [auxiliary_option_poly, map_mul, map_prod] at hP'
  have hW' : eval_polynomial_mv_polynomial (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [eval_rename_option]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : eval_polynomial_mv_polynomial (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ 𝒮.B ≠ 0 := by
    rw [eval_rename_option]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', eval_polynomial_mv_polynomial (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [eval_rename_option]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have h_ne_zero_699 : eval_polynomial_mv_polynomial (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ 𝒮.W = 0 := by rw [eval_rename_option]; exact hW
  have stable_subspace_of_commuting_span : ∀ J, 𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ J * aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ s =
      aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change J) := fun J => auxiliary_option_eval_formula 𝒮 arithmetic_analytic_parametrization_base_change t ϑ hP J
  have h_ne_zero_553 : 𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← stable_subspace_of_commuting_span I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (arithmetic_analytic_parametrization_base_change g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) 0 := by
    funext x; cases x <;> simp
  have exh_100 : ∀ l', 𝒮.extended_substitution (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) 0) l' *
      aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) = aeval (exi_109 t ϑ) (substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Sum.elim (fun g => D (arithmetic_analytic_parametrization_base_change g)) 0) l') := by
    intro l'; rw [← hz]; exact extended_substitution_mul_aeval 𝒮 arithmetic_analytic_parametrization_base_change t ϑ _ hP l'
  have hV : aeval (exi_109 t ϑ) (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change (fun g => D (arithmetic_analytic_parametrization_base_change g)) I l) /
      aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) =
      (𝒮.extended_substitution (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) 0) l *
          𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I -
        ∑ i, 𝒮.extended_substitution (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) 0) (I i) *
          𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Function.update I i l)) / 𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I := by
    have hnum : aeval (exi_109 t ϑ) (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change (fun g => D (arithmetic_analytic_parametrization_base_change g)) I l) =
        aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ (s + 1) *
        (𝒮.extended_substitution (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) 0) l *
          𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I -
        ∑ i, 𝒮.extended_substitution (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) 0) (I i) *
          𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Function.update I i l)) := by
      simp only [indexed_substitution_polynomial_1, map_sub, map_mul, map_sum, ← exh_100, ← stable_subspace_of_commuting_span]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) =
        aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change) ^ (s + 1) * 𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I := by
      rw [map_mul, ← stable_subspace_of_commuting_span]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') / aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)))
      (aeval (exi_109 t ϑ) (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change (fun g => D (arithmetic_analytic_parametrization_base_change g)) I l) /
        aeval (exi_109 t ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)) :=
    fun h => hnot (integral_adjoin_change_base κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have h_loc_3887 : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') / aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, h_loc_7295, h_loc_22068, h_mem_1405⟩ := hLog K κ' hfg _ h_loc_3887 _ hnot'
  have hpres : FieldExtensionData.derivation_compatible_with_field κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, h_mem_1567⟩ := h_mem_1405 δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) =
      algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.extended_substitution (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (arithmetic_analytic_parametrization_base_change g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, nested_polynomial_specialization 𝒮 h_loc_8475 _ _ t ϑ h_ne_zero_699 hW' hB l' (hA l')]
    exact h_mem_1567 _
  apply h_loc_22068
  rw [hV, updated_determinant_identity 𝒮 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self h_ne_zero_553, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ (Function.update I i l) / 𝒮.row_100 (algebraMap k K ∘ arithmetic_analytic_parametrization_base_change) t ϑ I =
        aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change (Function.update I i l)) / aeval (exi_109 t ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) := by
      rw [← stable_subspace_of_commuting_span, ← stable_subspace_of_commuting_span, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact h_loc_7295 _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev generated_intermediate_field (ϑ : prime_local_ring k s) : IntermediateField k (prime_local_ring k s) :=
  IntermediateField.adjoin k (Set.range coordinate_polynomial_family_1 ∪ {ϑ})

def local_field_generators (ϑ : prime_local_ring k s) : Fin s → generated_intermediate_field ϑ :=
  fun i => ⟨coordinate_polynomial_family_1 i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def local_field_parameter (ϑ : prime_local_ring k s) : generated_intermediate_field ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem normalized_generic_point_eq (ϑ : prime_local_ring k s) :
    (generated_intermediate_field ϑ).val ∘ exi_109 (local_field_generators ϑ) (local_field_parameter ϑ) = exi_109 coordinate_polynomial_family_1 ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem evaluation_generic_point_eq (ϑ : prime_local_ring k s) (p : MvPolynomial (Option (Fin s)) k) :
    (generated_intermediate_field ϑ).val (aeval (exi_109 (local_field_generators ϑ) (local_field_parameter ϑ)) p) = aeval (exi_109 coordinate_polynomial_family_1 ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← normalized_generic_point_eq ϑ]
  rfl

abbrev rational_base_field (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem mem_rational_base_field {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ rational_base_field (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem rational_base_field_extension (ϑ : prime_local_ring k s) :
    (⊤ : IntermediateField (rational_base_field (k := k) (generated_intermediate_field ϑ)) (generated_intermediate_field ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (local_field_generators ϑ)) ∪ {local_field_parameter ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : generated_intermediate_field ϑ) ∈
    IntermediateField.adjoin (rational_base_field (k := k) (generated_intermediate_field ϑ))
      (↑((Finset.univ.image (local_field_generators ϑ)) ∪ {local_field_parameter ϑ}) : Set (generated_intermediate_field ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [local_field_generators])
    · exact IntermediateField.subset_adjoin _ _ (by simp [local_field_parameter])
  · intro a
    have hmem : (algebraMap k (generated_intermediate_field ϑ) a) ∈ rational_base_field (k := k) (generated_intermediate_field ϑ) :=
      (mem_rational_base_field _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : rational_base_field (k := k) (generated_intermediate_field ϑ))
  · intro y z hy hz filtered_coefficient_height_estimate dependent_pair_germ_bound
    exact IntermediateField.add_mem _ filtered_coefficient_height_estimate dependent_pair_germ_bound
  · intro y hy filtered_coefficient_height_estimate
    exact IntermediateField.inv_mem _ filtered_coefficient_height_estimate
  · intro y z hy hz filtered_coefficient_height_estimate dependent_pair_germ_bound
    exact IntermediateField.mul_mem _ filtered_coefficient_height_estimate dependent_pair_germ_bound

omit [CharZero k] in
theorem integral_adjoin_image {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem generic_point_of_substituted_equation (hLog : FieldExtensionData.contraction_absolute_valuation_condition) (h_loc_6143 : FieldExtensionData.valuation_compatibility_with_absolute_values)
    (h_arg_3723 : FieldExtensionData.absolute_value_valuation_condition_1) (h_loc_8475 : derivation_evaluation_chain_rule_1) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : prime_local_ring k s) (hW : aeval (exi_109 coordinate_polynomial_family_1 ϑ) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (exi_109 coordinate_polynomial_family_1 ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (exi_109 coordinate_polynomial_family_1 ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') / aeval (exi_109 coordinate_polynomial_family_1 ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)))
      (aeval (exi_109 coordinate_polynomial_family_1 ϑ) (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change (fun g => D (arithmetic_analytic_parametrization_base_change g)) I l) /
        aeval (exi_109 coordinate_polynomial_family_1 ϑ) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)) := by
  obtain ⟨δ, hδ⟩ := exists_derivation_extension_4 h_loc_6143 h_arg_3723 hfg D (generated_intermediate_field ϑ)
  have hW' : aeval (exi_109 (local_field_generators ϑ) (local_field_parameter ϑ)) (subst arithmetic_analytic_parametrization_base_change 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (evaluation_generic_point_eq ϑ _).trans hW
  have hd' : aeval (exi_109 (local_field_generators ϑ) (local_field_parameter ϑ)) (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) ≠ 0 := by
    intro h
    apply hd
    rw [← evaluation_generic_point_eq, h]
    rfl
  have key := derivation_of_finitely_generated_extension 𝒮 arithmetic_analytic_parametrization_base_change hLog h_loc_8475 (rational_base_field (k := k) (generated_intermediate_field ϑ)) mem_rational_base_field
    (rational_base_field_extension ϑ) D δ hδ (local_field_generators ϑ) (local_field_parameter ϑ) hW' I hd' l
  have is_unit_of_matrix_base_change := integral_adjoin_image (generated_intermediate_field ϑ).val _ key
  have h_loc_4613 : (generated_intermediate_field ϑ).val '' (Set.range fun I' =>
      aeval (exi_109 (local_field_generators ϑ) (local_field_parameter ϑ)) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') /
        aeval (exi_109 (local_field_generators ϑ) (local_field_parameter ϑ)) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I)) =
      Set.range fun I' => aeval (exi_109 coordinate_polynomial_family_1 ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I') / aeval (exi_109 coordinate_polynomial_family_1 ϑ) (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, evaluation_generic_point_eq, evaluation_generic_point_eq]
  rw [h_loc_4613, map_div₀, evaluation_generic_point_eq, evaluation_generic_point_eq] at is_unit_of_matrix_base_change
  exact is_unit_of_matrix_base_change
end DifferentialCoordinateSystem
end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.DifferentialCoordinateSystem
