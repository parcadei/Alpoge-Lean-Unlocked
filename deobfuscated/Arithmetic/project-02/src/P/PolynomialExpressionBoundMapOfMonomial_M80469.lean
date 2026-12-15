import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace log_deriv_pullback

open MvPolynomial

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra L K] [Algebra F L] [Algebra F K]
  [IsScalarTower F L K]

def fg_adjoin_and_is_transcendence_basis (X : ProjectiveImageCriterion L K) (F : Type) [Field F] [Algebra F K] : IntermediateField F K :=
  IntermediateField.adjoin F (Set.range X.x)

def lifted_constraint_subspace (X : ProjectiveImageCriterion L K) : ProjectiveImageCriterion F (fg_adjoin_and_is_transcendence_basis X F) where
  M := X.M
  x i := ⟨X.x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  x_zero := Subtype.ext X.x_zero
  x_ne b h := X.x_ne b (congrArg Subtype.val h)
  integral_comparison_eq := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem mem_field_iff_mem_adjoin (X : ProjectiveImageCriterion L K) (a : K) : a ∈ projective_image_subfield X F ↔ a ∈ fg_adjoin_and_is_transcendence_basis X F := by
  rw [projective_image_subfield, fg_adjoin_and_is_transcendence_basis, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    IsScalarTower.algebraMap_eq F L K]
  rfl

theorem coe_aeval_intermediate_field {ι : Type} (E : IntermediateField F K) (z : ι → E) (P : MvPolynomial ι F) :
    ((aeval z P : E) : K) = aeval (fun i => (z i : K)) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show (E.val.comp (aeval z)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

theorem algebra_map_tower_compatibility {ι : Type} (y : ι → F) (P : MvPolynomial ι F) :
    algebraMap F L (aeval y P) = aeval (algebraMap F L ∘ y) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show ((Algebra.ofId F L).comp (aeval y)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

def polynomial_expression_bound_map_of_monomials {ι : Type} (φ : L →ₗ[F] F) : MvPolynomial ι L →+ MvPolynomial ι F where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_zero' := by ext m; exact map_zero φ
  map_add' P Q := by ext m; exact map_add φ _ _

theorem coeff_map_generators {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (d : ι →₀ ℕ) :
    (polynomial_expression_bound_map_of_monomials φ P).coeff d = φ (P.coeff d) := rfl

theorem linear_coeff_map_monomial {ι : Type} (φ : L →ₗ[F] F) (d : ι →₀ ℕ) (c : L) :
    polynomial_expression_bound_map_of_monomials φ (monomial d c) = monomial d (φ c) := by
  classical
  ext m
  rw [coeff_map_generators, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem coeff_projection_mul_map {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (h : MvPolynomial ι F) :
    polynomial_expression_bound_map_of_monomials φ (P * map (algebraMap F L) h) = polynomial_expression_bound_map_of_monomials φ P * h := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction h using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [map_monomial, monomial_mul_monomial, linear_coeff_map_monomial, linear_coeff_map_monomial, monomial_mul_monomial,
        mul_comm c,
        ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

theorem aeval_fraction_generators {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (y : ι → F) :
    aeval y (polynomial_expression_bound_map_of_monomials φ P) = φ (aeval (algebraMap F L ∘ y) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [linear_coeff_map_monomial, aeval_monomial, aeval_monomial]
    have h : (d.prod fun i k => (algebraMap F L ∘ y) i ^ k) =
        algebraMap F L (d.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm c, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem is_homogeneous_map_coeff_linear {ι : Type} (φ : L →ₗ[F] F) {P : MvPolynomial ι L} {e : ℕ}
    (h : P.IsHomogeneous e) : (polynomial_expression_bound_map_of_monomials φ P).IsHomogeneous e :=
  fun {d} hd => h fun h0 => hd (by rw [coeff_map_generators, h0, map_zero])

theorem exists_linear_form_ne_zero {v : L} (wed_100 : v ≠ 0) : ∃ φ : L →ₗ[F] F, φ v ≠ 0 := by
  by_contra h
  push Not at h
  exact wed_100 ((Module.forall_dual_apply_eq_zero_iff F v).1 h)

theorem algebraic_independence_of_ratios (X : ProjectiveImageCriterion L K) {n n' : ℕ} (hn : HasTrdeg_1 L K n) (hn' : HasTrdeg_1 F (fg_adjoin_and_is_transcendence_basis X F) n') :
    n ≤ n' := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨s', hs'⟩ := hn'
  have : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range X.x)) K := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.integral_comparison_eq ▸ trivial
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases h0 : t = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨t, ht⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => h0 ?_, ?_⟩
      · have h1 := congrArg (Polynomial.coeff · 1) h
        simp at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change t * (r / t) - r = 0
        rw [mul_div_cancel₀ _ h0, sub_self]
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range X.x)
  have h1 : Cardinal.mk t = n := by
    rw [ht.cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hind : AlgebraicIndependent F
      (fun u : t => (⟨u, IntermediateField.subset_adjoin F _ (polynomial_criterion_of_level_bounds u.2)⟩ : fg_adjoin_and_is_transcendence_basis X F)) := by
    apply AlgebraicIndependent.of_comp (fg_adjoin_and_is_transcendence_basis X F).val
    exact ht.1.restrictScalars (algebraMap F L).injective
  have h2 := hind.cardinalMk_le_trdeg
  rw [← hs'.cardinalMk_eq_trdeg, Cardinal.mk_fin, h1] at h2
  exact_mod_cast h2

theorem point_compatible_lift (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → F)
    (hy : point_character_compatible X (algebraMap F L ∘ y)) : point_character_compatible (lifted_constraint_subspace X (F := F)) y := by
  refine ⟨fun h => hy.1 ?_, fun G e hG h0 => ?_⟩
  · funext i
    change algebraMap F L (y i) = 0
    rw [show y i = 0 from congrFun h i, map_zero]
  · apply (algebraMap F L).injective
    rw [map_zero]
    refine (algebra_map_tower_compatibility (L := L) (ι := Fin (X.M + 1)) y G).trans ?_
    apply hy.2 _ e (hG.map _)
    have h1 := congrArg Subtype.val h0
    rw [coe_aeval_intermediate_field (L := L)] at h1
    exact h1

theorem coeff_projection_mul_variable_sub_const {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (k : ι) (c : F) :
    polynomial_expression_bound_map_of_monomials φ (P * (X k - C (algebraMap F L c))) = polynomial_expression_bound_map_of_monomials φ P * (X k - C c) := by
  rw [show (X k - C (algebraMap F L c) : MvPolynomial ι L) = map (algebraMap F L) (X k - C c) by
    simp, coeff_projection_mul_map]

theorem specialization_aeval_relation (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → F) {n n' : ℕ} (hle : n ≤ n')
    (hD : ∀ b (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval (fun a => X.x a / X.x b) G = 0 →
          aeval (fun a => X.x a / X.x b) (map (algebraMap F L) G') = 0)
    (hs : projective_coordinate_condition X n (algebraMap F L ∘ y)) : projective_coordinate_condition (lifted_constraint_subspace X (F := F)) n' y := by
  obtain ⟨b, σ, hb, h⟩ := hs
  refine ⟨b, fun j => if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b, fun h0 => hb ?_,
    fun (i : Fin (X.M + 1)) => ?_⟩
  · change algebraMap F L (y b) = 0
    rw [h0, map_zero]
  obtain ⟨s, r, hs0, hrel⟩ := h i
  simp only [Function.comp_apply, ← map_div₀] at hs0 hrel
  have h_ne_zero_1215 : aeval (algebraMap F L ∘ fun a => y a / y b) s ≠ 0 := by
    exact hs0
  obtain ⟨φ, hφ⟩ := exists_linear_form_ne_zero (F := F) h_ne_zero_1215
  refine ⟨polynomial_expression_bound_map_of_monomials φ s, fun j => if hj : (j : ℕ) < n then polynomial_expression_bound_map_of_monomials φ (r ⟨j, hj⟩) else 0, ?_, ?_⟩
  · exact (aeval_fraction_generators (ι := Fin (X.M + 1)) φ s (fun a => y a / y b)).trans_ne hφ
  · have key := hD b φ _ _ (fun d => coeff_map_generators φ _ d) hrel
    have hP : polynomial_expression_bound_map_of_monomials φ (s * (MvPolynomial.X i - C (algebraMap F L (y i / y b))) -
        ∑ x, r x * (MvPolynomial.X (σ x) - C (algebraMap F L (y (σ x) / y b)))) =
        polynomial_expression_bound_map_of_monomials φ s * (MvPolynomial.X i - C (y i / y b)) - ∑ j : Fin n',
          (if hj : (j : ℕ) < n then polynomial_expression_bound_map_of_monomials φ (r ⟨j, hj⟩) else 0) *
            (MvPolynomial.X (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) -
              C (y (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) / y b)) := by
      rw [map_sub, map_sum, coeff_projection_mul_variable_sub_const]
      simp only [coeff_projection_mul_variable_sub_const]
      congr 1
      refine Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (j : ℕ) < n := fun h' => hj ⟨⟨j, h'⟩, Fin.ext rfl⟩
        simp [hj']
      · intro j
        simp
    rw [hP] at key
    apply Subtype.val_injective
    rw [coe_aeval_intermediate_field (L := L), ZeroMemClass.coe_zero]
    exact key

theorem specialization_aeval_vanishing (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → F)
    (hy : point_character_compatible X (algebraMap F L ∘ y))
    (hD : ∀ (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval X.x G = 0 → aeval X.x (map (algebraMap F L) G') = 0)
    (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ) (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_mem_1209 : aeval (algebraMap F L ∘ y) H ≠ 0) (hmem : aeval X.x G / aeval X.x H ∈ fg_adjoin_and_is_transcendence_basis X F) :
    ∃ G' H' : MvPolynomial (Fin (X.M + 1)) F, G'.IsHomogeneous e ∧ H'.IsHomogeneous e ∧
      aeval y H' ≠ 0 ∧
      aeval X.x G / aeval X.x H =
        aeval X.x (map (algebraMap F L) G') / aeval X.x (map (algebraMap F L) H') ∧
      aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H =
        algebraMap F L (aeval y G' / aeval y H') := by
  have h_loc_17913 : aeval X.x H ≠ 0 := fun h => h_mem_1209 (hy.2 H e hH h)
  set a := aeval X.x G / aeval X.x H with ha
  obtain ⟨g, h, hh, hgh⟩ : ∃ g h : MvPolynomial (Fin (X.M + 1)) F,
      aeval X.x (map (algebraMap F L) h) ≠ 0 ∧
        a * aeval X.x (map (algebraMap F L) h) = aeval X.x (map (algebraMap F L) g) := by
    obtain ⟨r, hr, t, ht, exists_log_height_bound_of_monic⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨h, rfl⟩ := ht
    by_cases h0 : aeval X.x h = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [exists_log_height_bound_of_monic]
      simp [h0]
    · refine ⟨g, h, by rwa [aeval_map_algebraMap], ?_⟩
      rw [aeval_map_algebraMap, aeval_map_algebraMap, exists_log_height_bound_of_monic]
      exact div_mul_cancel₀ _ h0
  obtain ⟨φ, hφ⟩ := exists_linear_form_ne_zero (F := F) h_mem_1209
  have h_loc_15216 : aeval y (polynomial_expression_bound_map_of_monomials φ H) = φ (aeval (algebraMap F L ∘ y) H) := aeval_fraction_generators φ H y
  have h_ne_zero_1193 : aeval (algebraMap F L ∘ y) (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ H)) ≠ 0 := by
    rw [← algebra_map_tower_compatibility, h_loc_15216]
    exact fun h0 => hφ ((algebraMap F L).injective (by rw [h0, map_zero]))
  have h_ne_zero_1242 : aeval X.x (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ H)) ≠ 0 :=
    fun h0 => h_ne_zero_1193 (hy.2 _ e ((is_homogeneous_map_coeff_linear φ hH).map _) h0)
  have hrel : aeval X.x (G * map (algebraMap F L) h - H * map (algebraMap F L) g) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hgh, ha]
    have hGH : aeval X.x G / aeval X.x H * aeval X.x H = aeval X.x G := div_mul_cancel₀ _ h_loc_17913
    linear_combination (-(aeval X.x (map (algebraMap F L) h))) * hGH
  have h_loc_22248 := hD φ _ (polynomial_expression_bound_map_of_monomials φ (G * map (algebraMap F L) h - H * map (algebraMap F L) g))
    (fun d => coeff_map_generators φ _ d) hrel
  simp only [map_sub, map_mul, coeff_projection_mul_map] at h_loc_22248
  have h_loc_14304 : a = aeval X.x (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ G)) /
      aeval X.x (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ H)) := by
    rw [eq_div_iff h_ne_zero_1242]
    apply mul_right_cancel₀ hh
    linear_combination (aeval X.x (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ H))) * hgh - h_loc_22248
  refine ⟨polynomial_expression_bound_map_of_monomials φ G, polynomial_expression_bound_map_of_monomials φ H, is_homogeneous_map_coeff_linear φ hG, is_homogeneous_map_coeff_linear φ hH, h_loc_15216 ▸ hφ, h_loc_14304, ?_⟩
  have h_ne_zero_1114 : aeval X.x G = a * aeval X.x H := by rw [ha, div_mul_cancel₀ _ h_loc_17913]
  have h_loc_4869 : aeval X.x (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ G)) =
      a * aeval X.x (map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ H)) := by rw [h_loc_14304, div_mul_cancel₀ _ h_ne_zero_1242]
  have wed_100 := hy.2 (G * map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ H) - H * map (algebraMap F L) (polynomial_expression_bound_map_of_monomials φ G)) (e + e)
    ((hG.mul ((is_homogeneous_map_coeff_linear φ hH).map _)).sub (hH.mul ((is_homogeneous_map_coeff_linear φ hG).map _))) (by
      rw [map_sub, map_mul, map_mul, h_ne_zero_1114, h_loc_4869]
      ring)
  rw [map_sub, map_mul, map_mul] at wed_100
  rw [map_div₀, algebra_map_tower_compatibility, algebra_map_tower_compatibility, div_eq_div_iff h_mem_1209 h_ne_zero_1193]
  linear_combination wed_100

end log_deriv_pullback

theorem log_deriv_pullback : galois_compatibility_condition := by
  intro trdeg simple intermediate_field_compatibility_3 definition L K _ _ _ _ X hX
  classical
  choose A hA using definition L K
  refine ⟨A _ X.x ∪ Finset.univ.biUnion (fun b => A _ (fun i => X.x i / X.x b)), ?_⟩
  intro F _ _ hF y hy
  let _ : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero F := RingHom.charZero (algebraMap F L)
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨n', hn'⟩ := trdeg F (log_deriv_pullback.fg_adjoin_and_is_transcendence_basis X F) ⟨log_deriv_pullback.lifted_constraint_subspace X⟩
  have hle := log_deriv_pullback.algebraic_independence_of_ratios X hn hn'
  have hs := log_deriv_pullback.specialization_aeval_relation X y hle
    (fun b => hA _ (fun i => X.x i / X.x b) F (fun a ha => hF a
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ha⟩))))
    (simple L K X n _ hn hX hy)
  obtain ⟨A', φ', com_102, center_eq_comap_1⟩ := intermediate_field_compatibility_3 F (log_deriv_pullback.fg_adjoin_and_is_transcendence_basis X F)
    (log_deriv_pullback.lifted_constraint_subspace X) n' y hn' (log_deriv_pullback.point_compatible_lift X y hy) hs
  let f : log_deriv_pullback.fg_adjoin_and_is_transcendence_basis X F →+* K := algebraMap (log_deriv_pullback.fg_adjoin_and_is_transcendence_basis X F) K
  let e := A'.equivMapOfInjective f f.injective
  have key : ∀ (a' : log_deriv_pullback.fg_adjoin_and_is_transcendence_basis X F) (h : a' ∈ A') (c : K) (hc : c = f a')
      (h2 : c ∈ A'.map f), (φ'.comp e.symm.toRingHom) ⟨c, h2⟩ = φ' ⟨a', h⟩ := by
    intro a' h c hc h2
    subst hc
    have h3 : e.symm ⟨f a', h2⟩ = ⟨a', h⟩ := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change φ' (e.symm ⟨f a', h2⟩) = _
    rw [h3]
  refine ⟨A'.map f, φ'.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a ha
    rw [log_deriv_pullback.mem_field_iff_mem_adjoin] at ha
    rcases com_102 ⟨a, ha⟩ with h | ⟨h, h0⟩
    · exact Or.inl (Subring.mem_map.2 ⟨_, h, rfl⟩)
    · have hinv : a⁻¹ = f (⟨a, ha⟩⁻¹) := by
        rw [map_inv₀]
        rfl
      refine Or.inr ⟨hinv ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
      rw [key _ h _ hinv]
      exact h0
  · intro G H e' hG hH h_mem_1209 hmem
    rw [log_deriv_pullback.mem_field_iff_mem_adjoin] at hmem
    obtain ⟨G', H', hG', h_le_7456, h_loc_15216, hx, hyv⟩ := log_deriv_pullback.specialization_aeval_vanishing X y hy
      (hA _ X.x F (fun a ha => hF a (Finset.mem_union_left _ ha))) G H e' hG hH h_mem_1209 hmem
    obtain ⟨h, wed_100⟩ := center_eq_comap_1 G' H' e' hG' h_le_7456 h_loc_15216
    have hf : MvPolynomial.aeval X.x G / MvPolynomial.aeval X.x H =
        f (MvPolynomial.aeval (log_deriv_pullback.lifted_constraint_subspace X).x G' /
          MvPolynomial.aeval (log_deriv_pullback.lifted_constraint_subspace X).x H') := by
      have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) F,
          f (MvPolynomial.aeval (log_deriv_pullback.lifted_constraint_subspace X).x P) =
            MvPolynomial.aeval X.x (MvPolynomial.map (algebraMap F L) P) :=
        fun P => log_deriv_pullback.coe_aeval_intermediate_field (L := L) _ _ P
      rw [map_div₀, hcoe, hcoe, hx]
    refine ⟨hf ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
    rw [key _ h _ hf, wed_100]
    exact hyv.symm

end w_arith.ValuedFieldExtensions_1
