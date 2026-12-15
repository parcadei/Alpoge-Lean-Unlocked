module
public import P.AlgebraicIndependentIffRat_M57073
public import P.EvalTwoOptionEquivLeftEqAeval_M92764
public import P.Jump_M35996
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.OneMatrixAction_M60378
public import P.AlgOfSizeMap_M79032

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
open MvPolynomial w_arith.V.EffectiveForm_1 HomogeneousCoefficientSystem

variable (S : SmoothHomogeneousPresentation) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def coordinate_intermediate_field_2 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem mem_algebraic_closure_iff_is_algebraic {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ coordinate_intermediate_field_2 S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem algebraic_adjoin_descent {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (wed_100 : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (wed_100.option_iff_transcendental x).2 hx
  have h2 := (SmoothHomogeneousPresentation.algebraic_independent_iff_rat S (L := Ω) _).2 h1
  exact ((((SmoothHomogeneousPresentation.algebraic_independent_iff_rat S (L := Ω) v).2 wed_100).option_iff_transcendental x).1 h2) h

theorem aeval_mem_valuation_subring_of_coeffs_mem {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem aeval_map_int {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (intermediate_field_condition_108.aeval_alg_hom_apply f.toIntAlgHom x p).symm

theorem option_equiv_left_rename {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem algebraic_interpolation_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_loc_7162 : prime_ideal_bound_1 G) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) (δ : S.G.FieldValuedPoint L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.field_point_coordinate_condition_1 g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (definable_exists_of_reindexing : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).BaseChangeCompatibility definable_exists_of_reindexing) (hxo : definable_exists_of_reindexing h_loc_18639 = 1)
    (h_loc_3589 : is_specialization_over S.E ζ definable_exists_of_reindexing) (h_loc_21660 : is_specialization_over S.E definable_exists_of_reindexing ζ) (h_arg_14572 : t ⊆ T₀)
    (h_loc_18471 : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => definable_exists_of_reindexing s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => definable_exists_of_reindexing s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => definable_exists_of_reindexing s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.FieldValuedPoint C)
      (dot_product_ad_eq : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.BaseChangeCompatibility dot_product_ad_eq ∧ dot_product_ad_eq h_loc_18639 = 1 ∧ (∀ l, height_polynomial_bound (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval definable_exists_of_reindexing).toRingHom (algebraMap C Ω (dot_product_ad_eq l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (dot_product_ad_eq '' ↑(T₀ \ t))) (dot_product_ad_eq l)) ∧
      δ.Specialises_1 S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := int_109.1
  have h_loc_2215 := int_109.2.1
  have h_loc_5685 := int_109.2.2.1
  have hbc := hδ.1
  have h_loc_13085 := hδ.2.1
  have h_loc_21209 : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H h_ne_zero_173 h_loc_24104 h_loc_9833 using int_109.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have hlo_154 : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => h_ne_zero_173 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have h_loc_4721 : ∀ l, Bounded_1 g (lead l) := fun l => (h_loc_24104 l).option_equiv_coeff_constant _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have h_loc_10056 : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := aeval_int_ne_zero_of_independent h_loc_5685 (hlo_154 l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (intermediate_field_condition_108.aeval_alg_hom_apply (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => definable_exists_of_reindexing s
  have hxi : AlgebraicIndependent S.E u₀ := h_loc_18471.comp Sum.inl Sum.inl_injective
  have h_loc_11778 : AlgebraicIndependent ℚ u₀ := (SmoothHomogeneousPresentation.algebraic_independent_iff_rat S u₀).1 hxi
  have hxs : ∀ l, Alg_102 g u₀ (definable_exists_of_reindexing l) := fun l => by
    refine ⟨H l, h_ne_zero_173 l, h_loc_24104 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_loc_3589 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_loc_9833 l)
    rw [aeval_map_algebraMap, aeval_rename, ← e definable_exists_of_reindexing] at h1
    exact h1
  let ChainMatrixConditions : IntermediateField S.E Ω := coordinate_intermediate_field_2 S u₀
  haveI det_ne_zero_1 : IsScalarTower S.k ChainMatrixConditions Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, definable_exists_of_reindexing l ∈ ChainMatrixConditions := fun l => (mem_algebraic_closure_iff_is_algebraic S u₀ _).2 (is_algebraic_adjoin_of_alg_of_size h_loc_11778 (hxs l))
  let u : T₀ → ChainMatrixConditions := fun s => ⟨definable_exists_of_reindexing s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have h_loc_2978 : AlgebraicIndependent ℚ y := (SmoothHomogeneousPresentation.algebraic_independent_iff_rat S y).1 hyi
  obtain ⟨h_loc_10038, exists_subst_hom_preserving_constant, variable_degree_and_coeff_le, h_loc_22490⟩ := point_coordinate_subset_bound S hG hT hS Z h_loc_18639 ζ T₀ int_109 δ o b T hδ i₀ i₁ definable_exists_of_reindexing hxh hxo h_loc_2978
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap ChainMatrixConditions Ω (u s)) tt
  have h_loc_18550 : AlgebraicIndependent ℚ v := (SmoothHomogeneousPresentation.algebraic_independent_iff_rat S v).1 h_loc_18471
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have hme_102 : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.thousand_le_majorant g
    have h2 := hG.le_iterate_of_growth 2 g
    have := hG.mat_101 (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, Alg_102 (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact variable_degree_and_coeff_le s
    · exact h_loc_10038 s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact aeval_mem_valuation_subring_of_coeffs_mem (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have log_height_le_of_size_bound : ∀ j, Alg_102 (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact independent_family_cardinality_bound hT.1.2.2.1 h_loc_2978 hσ hτ hvs (h_loc_10038 l) (algebraic_adjoin_descent S h_loc_18550 (hwa (.inl l)))
    · exact independent_family_cardinality_bound hT.1.2.2.1 h_loc_2978 hσ hτ hvs (exists_subst_hom_preserving_constant l) (algebraic_adjoin_descent S h_loc_18550 (hwa (.inr (.inl l))))
    · exact independent_family_cardinality_bound hT.1.2.2.1 h_loc_2978 hσ hτ hvs (h_loc_22490 (lead l) (h_loc_4721 l) (h_loc_10056 l))
        (algebraic_adjoin_descent S h_loc_18550 (hwa (.inr (.inr l))))
  have h_loc_5804 : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.weight_lt_of_boundary_bound (G^[4] g)
    omega
  have h_mem_1736 : ∀ z, z ∈ (algebraMap ChainMatrixConditions Ω).range ↔ IsAlgebraic (gen fun i => algebraMap ChainMatrixConditions Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (mem_algebraic_closure_iff_is_algebraic S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (mem_algebraic_closure_iff_is_algebraic S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, h_le_2157, h_lt_654⟩ := h_loc_7162 (G (G^[4] g)) Ω ChainMatrixConditions T₀ t _ u tt w h_loc_5804 h_loc_18550 h_mem_1736 log_height_le_of_size_bound
  obtain ⟨c, hcle, hc0⟩ := exists_nonzero_multihomogeneous_eval ha0
  obtain ⟨w', h_arg_2208, hspec⟩ := h_lt_654 (G (G (G^[4] g))) c (hG.weight_lt_of_boundary_bound _).le (fun i => (hcle i).trans h_le_2157) hc0
  let exists_ring_maps_with_nilpotent_images : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let h_loc_879 : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap ChainMatrixConditions Ω (Sum.elim (fun i => (c i : ChainMatrixConditions)) w' j)
  have h_loc_12067 : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) ChainMatrixConditions, aeval exists_ring_maps_with_nilpotent_images q = 0 → aeval h_loc_879 q = 0 := by
    intro q hq
    exact (intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom ChainMatrixConditions ChainMatrixConditions Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := ChainMatrixConditions) exists_ring_maps_with_nilpotent_images h_loc_879 h_loc_12067
  let A : Subalgebra ChainMatrixConditions Ω :=
    (aeval exists_ring_maps_with_nilpotent_images : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) ChainMatrixConditions →ₐ[ChainMatrixConditions] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨exists_ring_maps_with_nilpotent_images j, X j, aeval_X exists_ring_maps_with_nilpotent_images j⟩
  let h_loc_17204 : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let h_loc_4121 : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have h_lt_860 : Function.Injective h_loc_17204 := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_loc_2791 : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let antilinear_part_eq : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let dot_product_ad_eq : Fin (S.r + 1) → ChainMatrixConditions := fun l => w' (.inl l)
  have h_loc_8490 : ∀ l, φ (h_loc_2791 l) = algebraMap ChainMatrixConditions Ω (dot_product_ad_eq l) := fun l => hφ _
  have h_loc_3979 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (intermediate_field_condition_108.aeval_alg_hom_apply (h_loc_4121.restrictScalars S.k) e p).symm
  have h_loc_7000 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (intermediate_field_condition_108.aeval_alg_hom_apply (h_loc_17204.restrictScalars S.k) e p).symm
  have h_loc_23731 : ∀ i, aeval h_loc_2791 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_loc_7000]
    exact (intermediate_field_condition_108.aeval_alg_hom_apply (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have h_loc_17621 : ∀ i, aeval antilinear_part_eq (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_loc_7000]
    exact (intermediate_field_condition_108.aeval_alg_hom_apply (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have h_loc_15566 : ∀ i, aeval dot_product_ad_eq (S.ρ i) = 0 := fun i => by
    apply (algebraMap ChainMatrixConditions Ω).injective
    rw [map_zero]
    refine (intermediate_field_condition_108.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.k ChainMatrixConditions Ω) dot_product_ad_eq (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k ChainMatrixConditions Ω (dot_product_ad_eq l)) = fun l => φ (h_loc_2791 l) :=
      funext fun l => (h_loc_8490 l).symm
    rw [e, ← h_loc_3979, h_loc_23731 i, map_zero]
  have h_loc_4566 : h_loc_2791 h_loc_18639 = 1 := Subtype.ext (by show i₀ (ζ h_loc_18639) = 1; rw [hZc.2.1, map_one])
  have h_loc_19498 : dot_product_ad_eq h_loc_18639 = 1 := (algebraMap ChainMatrixConditions Ω).injective (by rw [← h_loc_8490, h_loc_4566, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.FieldValuedPoint ChainMatrixConditions, κ.BaseChangeCompatibility dot_product_ad_eq :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_15566 ⟨h_loc_18639, hZc.1, by rw [h_loc_19498]; exact one_ne_zero⟩
  have h_loc_5249 : antilinear_part_eq o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨h_arg_7769, h_arg_8573⟩ : ∃ p : S.G.FieldValuedPoint Ω, p.BaseChangeCompatibility fun l => φ (antilinear_part_eq l) :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous (fun i => by rw [← h_loc_3979, h_loc_17621 i, map_zero])
      ⟨o, hbc.1, by show φ (antilinear_part_eq o) ≠ 0; rw [h_loc_5249, map_one]; exact one_ne_zero⟩
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps h_loc_17204 h_lt_860 h_loc_4121
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).BaseChangeCompatibility fun l => h_loc_17204 (h_loc_2791 l) :=
    S.G.base_change_compatibility_map S.homogeneous _ h_loc_2215
  have prime_measure_eq_3 : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).BaseChangeCompatibility fun l => h_loc_17204 (antilinear_part_eq l) :=
    S.G.base_change_compatibility_map S.homogeneous _ h_loc_13085
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k ChainMatrixConditions Ω) κ).BaseChangeCompatibility fun l => h_loc_4121 (h_loc_2791 l) := by
    have e : (fun l => h_loc_4121 (h_loc_2791 l)) = fun l => IsScalarTower.toAlgHom S.k ChainMatrixConditions Ω (dot_product_ad_eq l) := funext h_loc_8490
    rw [e]
    exact S.G.base_change_compatibility_map S.homogeneous _ hκ
  have h1 := J.add_mem ((blo_104 _ _).2 ⟨h_loc_2791, hZ', hka⟩) ((blo_104 _ _).2 ⟨antilinear_part_eq, prime_measure_eq_3, h_arg_8573⟩)
  obtain ⟨z₂, hz₂, h_arg_5133⟩ := (blo_104 _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap ChainMatrixConditions A ⟨definable_exists_of_reindexing l, hxC l⟩
  have h_loc_12964 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).BaseChangeCompatibility fun l => h_loc_17204 (z₃ l) := hxh
  have h_loc_22001 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).BaseChangeCompatibility fun l => h_loc_4121 (z₃ l) := by
    have e : (fun l => h_loc_4121 (z₃ l)) = definable_exists_of_reindexing := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := homogeneous_family_embedding (h_loc_17204.restrictScalars S.k) h_lt_860 (h_loc_4121.restrictScalars S.k) z₂ z₃ hz₂ h_loc_12964 h_arg_5133 h_loc_22001
  have prime_condition_of_integral_matrix : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), dot_product_ad_eq s = (c ⟨s, hs⟩ : ChainMatrixConditions) := fun s hs => by
    apply (algebraMap ChainMatrixConditions Ω).injective
    rw [← h_loc_8490]
    have e : h_loc_2791 s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have h_loc_2859 : ∀ l, aeval (fun o : Option T₀ => o.elim (h_loc_2791 l) fun s : T₀ => h_loc_2791 s) (H l) = 0 := fun l => by
    apply h_lt_860
    rw [map_zero]
    refine (aeval_map_int h_loc_17204.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => h_loc_17204.toRingHom (o.elim (h_loc_2791 l) fun s : T₀ => h_loc_2791 s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← aeval_map_int, h_loc_9833 l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (dot_product_ad_eq '' ↑(T₀ \ t))) (dot_product_ad_eq l) := by
    intro l
    refine algebraic_of_eval_relation _ (fun s : T₀ => dot_product_ad_eq s) (fun s => ?_) (dot_product_ad_eq l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [prime_condition_of_integral_matrix s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap ChainMatrixConditions Ω).injective
      rw [map_zero, aeval_map_int]
      have e : (fun o : Option T₀ => algebraMap ChainMatrixConditions Ω (o.elim (dot_product_ad_eq l) fun s : T₀ => dot_product_ad_eq s)) =
          fun o => φ.toRingHom (o.elim (h_loc_2791 l) fun s : T₀ => h_loc_2791 s) := by
        funext o
        cases o <;> simp [h_loc_8490]
      rw [e, ← aeval_map_int, h_loc_2859 l, map_zero]
    · intro h0
      have wed_100 : aeval (fun s : T₀ => h_loc_2791 s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply h_lt_860
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (h_loc_10056 l))
        congr 1
        exact (aeval_map_int h_loc_17204.toRingHom _ _)
      have h2 := congrArg φ wed_100
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => h_loc_2791 s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => h_loc_2791 s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => h_loc_2791 s) (lead l)) from rfl,
          aeval_map_int]
        have e : (fun s : T₀ => φ.toRingHom (h_loc_2791 s)) = fun s : T₀ => algebraMap ChainMatrixConditions Ω (dot_product_ad_eq s) :=
          funext fun s => h_loc_8490 s
        rw [e, ← aeval_map_int, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' measure_consistency h_loc_15332 h_arg_6272 using fun l => h_arg_2208 (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.iterate_le_size_add_mul (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, height_polynomial_bound (G^[40] g) (R l) := fun l => by
    have hb := (h_loc_15332 l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.option_equiv_coeff_constant k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have h_loc_10868 : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have hlo_200 : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => measure_consistency l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, option_equiv_left_rename]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact aeval_int_ne_zero_of_independent h_loc_5685 hlo_200
  have hR : ∀ l, (R l).eval₂ (aeval definable_exists_of_reindexing).toRingHom (algebraMap ChainMatrixConditions Ω (dot_product_ad_eq l)) = 0 := fun l => by
    simp only [R]
    rw [eval_two_option_equiv_left_eq_aeval_1, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap ChainMatrixConditions Ω (dot_product_ad_eq l)) definable_exists_of_reindexing) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap ChainMatrixConditions Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← aeval_map_int, h_arg_6272 l, map_zero]
  have hδδ' : δ.Specialises_1 S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (FieldValuedPoint.specialises_iff_vanishing h_loc_13085 (S.G.base_change_compatibility_map S.homogeneous _ h_loc_13085) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (intermediate_field_condition_108.aeval_alg_hom_apply i₁ b q).trans (by rw [hq, map_zero])
  have h_loc_13661 := FieldValuedPoint.point_specialization_of_base_change h_loc_17204 h_lt_860 h_loc_4121 antilinear_part_eq prime_measure_eq_3 h_arg_8573
  refine ⟨ChainMatrixConditions, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, det_ne_zero_1, κ, dot_product_ad_eq,
    R, hκ, h_loc_19498, hRb, h_loc_10868, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans h_loc_13661

end Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
