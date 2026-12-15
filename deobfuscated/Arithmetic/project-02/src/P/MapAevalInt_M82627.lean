import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone.IntermediateFieldMvPolynomial_1
open MvPolynomial Module w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

private theorem map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def specialize_except_none {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem eval_specialize_option_1 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (specialize_except_none H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [specialize_except_none, ← Polynomial.coe_evalRingHom, map_aeval_int]
  congr 2
  funext o
  cases o <;> simp

private theorem map_polynomial_specialization {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (specialize_except_none H u).map f = specialize_except_none H (f ∘ u) := by
  rw [specialize_except_none, ← Polynomial.coe_mapRingHom, map_aeval_int]
  congr 2
  funext o
  cases o <;> simp

private theorem specialize_eq_map_option_equiv {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : specialize_except_none H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, map_aeval_int]
  unfold specialize_except_none
  congr 2
  funext o
  cases o <;> simp

private theorem specialize_ne_zero_of_independent {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    specialize_except_none H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((specialize_eq_map_option_equiv H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem algebraic_size_invariant_under_equivalence {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : Alg_102 g (f ∘ y) (f x) ↔ Alg_102 g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold Alg_102 Exceptional_1
  simp only [he, ← map_aeval_int, map_eq_zero_iff f hf]

private theorem alg_106 {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : Alg_102 g y (y l) := by
  classical
  refine ⟨X none - X (some l), ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option ι) ℤ => p.coeff (Finsupp.single none 1)) h
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le) |>.trans hg
  · have hsub : (X none - X (some l) : MvPolynomial (Option ι) ℤ).support ⊆
        {Finsupp.single none 1, Finsupp.single (some l) 1} := by
      intro m hm
      have := support_sub (Option ι) (X none : MvPolynomial (Option ι) ℤ) (X (some l)) hm
      simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    calc ∑ a ∈ (X none - X (some l) : MvPolynomial (Option ι) ℤ).support, ((X none - X (some l) :
          MvPolynomial (Option ι) ℤ).coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single none 1, Finsupp.single (some l) 1} : Finset (Option ι →₀ ℕ)),
          ((X none - X (some l) : MvPolynomial (Option ι) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 2 := by
          rw [Finset.sum_pair (by simp [Finsupp.single_eq_single_iff])]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      _ ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

private theorem adjoin_preimage_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem exists_bounded_field_generators (G : ℕ → ℕ) (hC : adapted_basis_valuation_condition G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, Alg_102 s τ (w i)) ∧
        (∀ a, Alg_102 s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), Alg_102 s (ρ ∘ τ) x → ∃ a, Alg_102 s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let h_loc_17595 : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have h_loc_686 : IsTranscendenceBasis ℚ h_loc_17595 :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let h_loc_2311 : FinitelyIndexedField := { K := Ω, τ := Fin n, y := h_loc_17595, indep := h_loc_686.1 }
  have h_loc_19067 : {f : Ω | Alg_102 s h_loc_17595 f}.Finite := (hC h_loc_2311 s (by simpa [h_loc_2311] using hns)).1
  set W : Set Ω := {f : Ω | Alg_102 s h_loc_17595 f} with hW
  let CyclotomicBaseField : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have tau_le : ∀ l, h_loc_17595 l ∈ W := fun l => alg_106 h_loc_17595 l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → CyclotomicBaseField := fun l => ⟨h_loc_17595 l, IntermediateField.subset_adjoin ℚ W (tau_le l)⟩
  have hinj : Function.Injective (CyclotomicBaseField.val : CyclotomicBaseField →+* Ω) := CyclotomicBaseField.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp CyclotomicBaseField.val CyclotomicBaseField.val.injective h_loc_686
  have hsize : ∀ a : CyclotomicBaseField, Alg_102 s τ a ↔ (a : Ω) ∈ W := fun a =>
    (algebraic_size_invariant_under_equivalence (CyclotomicBaseField.val : CyclotomicBaseField →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ CyclotomicBaseField).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, h_loc_19067.preimage Subtype.val_injective.injOn, adjoin_preimage_eq_top W⟩
  let parameter_matrix_3 : FinitelyIndexedField := { K := CyclotomicBaseField, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨h_loc_22224, h_arg_10312⟩ := hC parameter_matrix_3 s (by simpa [parameter_matrix_3] using hns)
  set IntegralPolynomials : Set CyclotomicBaseField := {f : CyclotomicBaseField | Alg_102 s τ f} with h_arg_1658
  have h_loc_3414 : IntegralPolynomials = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := h_loc_22224.toFinset
  refine ⟨CyclotomicBaseField, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : CyclotomicBaseField), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ h_loc_22224]; exact h_arg_10312
  · intro i
    exact (h_loc_22224.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, h_loc_22224.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : CyclotomicBaseField)) = Subtype.val ⁻¹' W := by
      rw [← h_loc_3414]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (h_loc_22224.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, h_loc_22224.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact adjoin_preimage_eq_top W
  · intro L _ ρ x hx
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
    have hp0 : specialize_except_none H τ ≠ 0 := specialize_ne_zero_of_independent H τ hbasis.1 h_ne_zero_173
    have h_mem_81 : ∀ y ∈ ((specialize_except_none H τ).map (CyclotomicBaseField.val : CyclotomicBaseField →+* Ω)).roots, y ∈ (CyclotomicBaseField.val : CyclotomicBaseField →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, map_polynomial_specialization, eval_specialize_option_1] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, h_ne_zero_173, h_loc_24104, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (specialize_except_none H τ).roots = (specialize_except_none H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (CyclotomicBaseField.val : CyclotomicBaseField →+* Ω)) hinj (specialize_except_none H τ)
      rw [Multiset.filter_eq_self.2 h_mem_81] at h1
      rw [← Multiset.card_map (CyclotomicBaseField.val : CyclotomicBaseField →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have h_lt_505 : (specialize_except_none H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (specialize_except_none H τ).roots.map ρ = ((specialize_except_none H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le h_lt_505) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((specialize_except_none H τ).map ρ).roots := by
      rw [Polynomial.mem_roots h_lt_505, Polynomial.IsRoot, map_polynomial_specialization, eval_specialize_option_1]
      exact h_loc_17913
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, eval_specialize_option_1] at ha
    exact ha

end w_arith.PolynomialLinearAlgebra_1.Cone.IntermediateFieldMvPolynomial_1
