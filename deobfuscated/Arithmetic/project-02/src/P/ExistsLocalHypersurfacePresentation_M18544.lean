import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace IntermediateFieldPolynomialEval

open MvPolynomial

def bivariate_of_coefficients_3 {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ rank_preserving_evaluation_bound a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem plane_polynomial_eq {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    energy_gap_le_perturbed_norm_sq a b c = bivariate_of_coefficients_3 a b c := rfl

theorem map_bivariate_polynomial {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (bivariate_of_coefficients_3 a b c) = bivariate_of_coefficients_3 a b (fun p => φ (c p)) := by
  simp [bivariate_of_coefficients_3, map_sum]

theorem bivariate_polynomial_congr {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ rank_preserving_evaluation_bound a b, c p = c' p) : bivariate_of_coefficients_3 a b c = bivariate_of_coefficients_3 a b c' := by
  unfold bivariate_of_coefficients_3
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem map_eval_1 {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def polynomial_and_partials {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem map_optional_partial_derivative {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (polynomial_and_partials P o) = polynomial_and_partials (map φ P) o := by
  cases o <;> simp [polynomial_and_partials, pderiv_map]

theorem plane_point_iff_eval_zero {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    plane_polynomial_at_point f p ↔ ∀ o, eval p (polynomial_and_partials f o) = 0 := by
  simp [plane_polynomial_at_point, Option.forall, polynomial_and_partials]


theorem finite_quadratic_presentation_locus (hPG : intermediate_field_equation_condition) {k F : Type} [Field k] [Field F] [Algebra k F]
    [IsCurveFunctionField k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place_1 k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : QuadraticAlgebraPresentation F a b c x y P) :
    {p : Fin 2 → k | plane_polynomial_at_point (energy_gap_le_perturbed_norm_sq a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem algebraic_of_finite_invariant_locus (hSub : intermediate_field_fg_and_fixed_point_laws) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | plane_polynomial_at_point f p}.Finite) {p : Fin 2 → Ω} (hp : plane_polynomial_at_point f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (plane_point_iff_eval_zero _ _).2 fun o => ?_
    have h1 := map_eval_1 (σ : Ω →+* Ω) s (polynomial_and_partials f o)
    rw [(plane_point_iff_eval_zero _ _).1 hs o, map_zero, map_optional_partial_derivative, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have h_loc_24780 : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (h_loc_24780 σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have h_ne_zero_368 : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => h_ne_zero_368 (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem is_algebraic_of_adjoin {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have h_loc_14464 : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, h_loc_14464 l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, tan_101, h_arg_11837⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 tan_101, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h_arg_11837
  exact hA.restrictScalars (R := E)

abbrev bid_100 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(rank_preserving_evaluation_bound a b) ⊕ (↥Z × Fin 2)

abbrev plane_point_data (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def bidegree_relation_polynomial (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (bid_100 a b Z) ℂ :=
  if h : p ∈ rank_preserving_evaluation_bound a b then X (Sum.inl ⟨p, h⟩) else 0

def exists_local_hypersurface_presentation (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : plane_point_data Z) : MvPolynomial (bid_100 a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (polynomial_and_partials (bivariate_of_coefficients_3 a b (bidegree_relation_polynomial a b Z)) l.2)

def eval_cone_base (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : bid_100 a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun sum_imaginary_smul_eq => sum_imaginary_smul_eq.1.1 sum_imaginary_smul_eq.2)

theorem eval_optional_partial_derivative_map {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (bid_100 a b Z) ℂ →+* S) (l : plane_point_data Z) :
    φ (exists_local_hypersurface_presentation a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (polynomial_and_partials (bivariate_of_coefficients_3 a b fun p => φ (bidegree_relation_polynomial a b Z p)) l.2) := by
  rw [exists_local_hypersurface_presentation, map_eval_1, map_optional_partial_derivative, map_bivariate_polynomial]

theorem mem_rank_bound_of_rounding {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ rank_preserving_evaluation_bound a b := by
  simp [rank_preserving_evaluation_bound]
  omega

end IntermediateFieldPolynomialEval

open IntermediateFieldPolynomialEval MvPolynomial in
theorem intermediate_field_polynomial_condition_51 : polynomial_relation_bound_1 := by
  classical
  intro h_arg_12729 h_arg_14057 h_ne_zero_828 hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, int_109, h_arg_1290⟩ := h_arg_12729 a b ha hb hab
  obtain ⟨Z', h_arg_8221, h_arg_14098⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (eval_cone_base a b c₀ Z') (exists_local_hypersurface_presentation a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (plane_point_iff_eval_zero _ _).1 (h_arg_1290 z (h_arg_8221 z.2)) o
    rw [eval_optional_partial_derivative_map, bivariate_polynomial_congr a b (c' := c₀) fun p hp => by
      simp [bidegree_relation_polynomial, hp, eval_cone_base]]
    simp only [eval_X, eval_cone_base, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, trace_bound_of_entry_bounds, h_le_1129⟩ :=
    h_arg_14057 (bid_100 a b Z') (plane_point_data Z') (exists_local_hypersurface_presentation a b Z') (eval_cone_base a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ rank_preserving_evaluation_bound a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (bidegree_relation_polynomial a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ rank_preserving_evaluation_bound a b <;> simp [bidegree_relation_polynomial, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have h_loc_13305 : ∀ z, plane_polynomial_at_point (energy_gap_le_perturbed_norm_sq a b c) (q z) := by
    intro z
    refine (plane_point_iff_eval_zero _ _).2 fun o => ?_
    have h1 := eval_optional_partial_derivative_map (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [eval_cone_base, sub_eq_zero] using h1
  have h_loc_1941 : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), mem_rank_bound_of_rounding ha⟩)) (by simpa [c, mem_rank_bound_of_rounding ha] using h0)
    exact hc₀ (by simpa [eval_cone_base] using h1)
  obtain ⟨F, _, _, _, modular_invariant_identity, analytic_relation_fraction, P, hP⟩ := h_ne_zero_828 Ω a b c ha hb hab h_loc_1941
  have h_loc_17065 := hPG Ω F a b c modular_invariant_identity analytic_relation_fraction P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact h_loc_13305 z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at h_loc_17065
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at h_le_1129
  set E := IntermediateField.adjoin ℂ (c '' rank_preserving_evaluation_bound a b)
  have h_loc_15537 : ∀ p ∈ rank_preserving_evaluation_bound a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := finite_quadratic_presentation_locus hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, h_loc_15537 j.1 j.2⟩ : E)
    · refine algebraic_of_finite_invariant_locus hSub E (energy_gap_le_perturbed_norm_sq a b c) (fun σ hσ => ?_) hfin (h_loc_13305 z) i
      rw [plane_polynomial_eq, map_bivariate_polynomial]
      exact bivariate_polynomial_congr a b fun p hp => hσ _ (h_loc_15537 p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, modular_invariant_identity, analytic_relation_fraction,
    P, s, hP, ?_, trace_bound_of_entry_bounds, ?_, is_algebraic_of_adjoin E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
