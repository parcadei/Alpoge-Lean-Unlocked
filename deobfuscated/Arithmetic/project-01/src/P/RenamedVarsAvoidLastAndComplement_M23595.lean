module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {n : ℕ}

private def rename_subset_variables (S : Finset (Fin n)) :
    MvPolynomial S ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  rename fun i : S => (i : Fin n).castSucc

private def adjoin_variable_hom (S : Finset (Fin n)) :
    Polynomial (MvPolynomial S ℤ) →+* MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.eval₂RingHom (rename_subset_variables S).toRingHom (X (Fin.last n))

private theorem adjoin_variable_monomial (S : Finset (Fin n)) (k : ℕ) (a : MvPolynomial S ℤ) :
    adjoin_variable_hom S (Polynomial.monomial k a) =
      rename_subset_variables S a * X (Fin.last n) ^ k := by
  simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private def split_polynomial_variable (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  aeval (Fin.lastCases Polynomial.X fun i => Polynomial.C (X i))

private theorem degree_of_eq_zero_of_not_mem_vars {σ : Type*} {i : σ} {f : MvPolynomial σ ℤ}
    (h : i ∉ f.vars) : f.degreeOf i = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro m hm
  by_contra eva_108
  exact h ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

private theorem renamed_vars_avoid_last_and_complement (S : Finset (Fin n)) (a : MvPolynomial S ℤ) :
    ∀ v ∈ (rename_subset_variables S a).vars,
      v ≠ Fin.last n ∧ ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc := by
  classical
  intro v wed_100
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ a wed_100)
  refine ⟨Fin.castSucc_ne_last _, fun x hx heq => ?_⟩
  have hix : (i : Fin n) = x := Fin.castSucc_injective _ heq
  exact (Finset.mem_sdiff.mp hx).2 (hix ▸ i.2)

private theorem variable_hom_supported (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    adjoin_variable_hom S p ∈
      supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} := by
  simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact mem_supported.mpr fun v wed_100 => (renamed_vars_avoid_last_and_complement S _ v wed_100).2
  · exact X_mem_supported.mpr fun x _ h => Fin.castSucc_ne_last x h.symm

private theorem degree_of_adjoin_variable_le (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    (adjoin_variable_hom S p).degreeOf (Fin.last n) ≤ p.natDegree := by
  classical
  simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degree_of_eq_zero_of_not_mem_vars fun h =>
    (renamed_vars_avoid_last_and_complement S _ _ h).1 rfl, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  simp only [degreeOf_X, ↓reduceIte, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem pderiv_adjoin_variable (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    pderiv (Fin.last n) (adjoin_variable_hom S p) =
      adjoin_variable_hom S (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    have h0 : pderiv (Fin.last n) (rename_subset_variables S a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => (renamed_vars_avoid_last_and_complement S a _ h).1 rfl
    simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, pderiv_mul, h0, pderiv_pow, pderiv_X_self,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    ring

private theorem linear_substitution_last_variable (lam : Fin n → ℤ) :
    linear_substitution_1 lam (X (Fin.last n)) = ∑ l, C (lam l) * X l := by
  rw [linear_substitution_1, aeval_X, Fin.lastCases_last]

private theorem linear_substitution_cast_succ (lam : Fin n → ℤ) (i : Fin n) :
    linear_substitution_1 lam (X i.castSucc) = X i := by
  rw [linear_substitution_1, aeval_X, Fin.lastCases_castSucc]

private theorem linear_substitution_rename (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (a : MvPolynomial S ℤ) :
    linear_substitution_1 lam (rename_subset_variables S a) = rename (fun i : S => (i : Fin n)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [rename_subset_variables, linear_substitution_1]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, rename_subset_variables, rename_X, rename_X,
      linear_substitution_cast_succ]

private theorem linear_substitution_adjoin_variable (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (p : Polynomial (MvPolynomial S ℤ)) :
    linear_substitution_1 lam (adjoin_variable_hom S p) =
      p.eval₂ (rename fun i : S => (i : Fin n)).toRingHom (∑ l, C (lam l) * X l) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | monomial k a =>
    simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      linear_substitution_rename, linear_substitution_last_variable]

private theorem univariate_adjoin_variable_eq_map (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    split_polynomial_variable n (adjoin_variable_hom S p) =
      p.map (rename fun i : S => (i : Fin n)).toRingHom := by
  have hme_109 : ∀ a : MvPolynomial S ℤ, split_polynomial_variable n (rename_subset_variables S a) =
      Polynomial.C (rename (fun i : S => (i : Fin n)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [rename_subset_variables, split_polynomial_variable]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      simp [rename_subset_variables, split_polynomial_variable]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial k a =>
    rw [adjoin_variable_monomial, map_mul, map_pow, hme_109, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [split_polynomial_variable]

private theorem nat_degree_le_last_degree (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (split_polynomial_variable n f).natDegree ≤ f.degreeOf (Fin.last n) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine le_trans ?_ (monomial_le_degreeOf _ hm)
  have hsplit : split_polynomial_variable n (monomial m (f.coeff m)) =
      Polynomial.C (C (f.coeff m) * ∏ i : Fin n, X i ^ m i.castSucc) *
        Polynomial.X ^ m (Fin.last n) := by
    rw [split_polynomial_variable, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_castSucc]
    simp [map_prod]
    ring
  rw [hsplit]
  exact Polynomial.natDegree_C_mul_X_pow_le _ _

private theorem nat_degree_le_degree_of_adjoin_variable (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    p.natDegree ≤ (adjoin_variable_hom S p).degreeOf (Fin.last n) := by
  calc p.natDegree = (p.map (rename fun i : S => (i : Fin n)).toRingHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (rename_injective _ Subtype.val_injective) p).symm
    _ = (split_polynomial_variable n (adjoin_variable_hom S p)).natDegree := by
        rw [univariate_adjoin_variable_eq_map]
    _ ≤ _ := nat_degree_le_last_degree _

private theorem exists_adjoin_variable_of_vars_subset (S : Finset (Fin n))
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ∀ v ∈ f.vars, ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc) :
    ∃ r, adjoin_variable_hom S r = f := by
  have hmem : f ∈ supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} :=
    mem_supported.mpr fun v wed_100 => hf v wed_100
  clear hf
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨v, wed_100, rfl⟩ := hy
    induction v using Fin.lastCases with
    | last => exact ⟨Polynomial.X, by simp [adjoin_variable_hom]⟩
    | cast u =>
      have hu : u ∈ S := by
        by_contra hu
        exact wed_100 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) rfl
      exact ⟨Polynomial.C (X ⟨u, hu⟩), by simp [adjoin_variable_hom, rename_subset_variables]⟩
  | algebraMap c => exact ⟨Polynomial.C (C c), by simp [adjoin_variable_hom, rename_subset_variables]⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r + t, by rw [map_add, hr, ht]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r * t, by rw [map_mul, hr, ht]⟩

private theorem exists_denominator_of_mem_subfield_closure {A L : Type} [CommRing A] [Field L]
    (ι : A →+* L) {c : L} (hc : c ∈ Subfield.closure (Set.range ι)) :
    ∃ d, ι d ≠ 0 ∧ ι d * c ∈ Set.range ι := by
  rw [Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  have hr : Subring.closure (Set.range ι) = ι.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hy
  obtain ⟨d, rfl⟩ := RingHom.mem_range.mp hz
  by_cases hd : ι d = 0
  · exact ⟨1, by simp, 0, by simp [hd]⟩
  · exact ⟨d, hd, a, by field_simp⟩

private theorem exists_annihilator_of_clear_denominators {A L : Type} [CommRing A] [Field L] (ι : A →+* L)
    (w : L) (p : Polynomial L) (hp : p ≠ 0) (hw : p.eval w = 0)
    (hc : ∀ i, ∃ d, ι d ≠ 0 ∧ ι d * p.coeff i ∈ Set.range ι) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ ι w = 0 := by
  classical
  choose d has_matrix_derivative_at_ratio hdc using hc
  have he : ι (∏ i ∈ p.support, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => has_matrix_derivative_at_ratio i
  have hlift : Polynomial.C (ι (∏ i ∈ p.support, d i)) * p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨a, ha⟩ := hdc i
      refine ⟨(∏ j ∈ p.support.erase i, d j) * a, ?_⟩
      rw [map_mul, ha, ← Finset.mul_prod_erase p.support d hi, map_mul]
      ring
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    rcases mul_eq_zero.mp hq.symm with h | h
    · exact he (Polynomial.C_eq_zero.mp h)
    · exact hp h
  · rw [← Polynomial.eval_map, hq, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

private theorem linear_substitution_evaluation_compatibility {L : Type} [Field L]
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (ι : MvPolynomial S ℤ →+* L)
    (hι : ι = ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
    (hinj : Function.Injective ι) (w : L) (hw : ψ (∑ l, C (lam l) * X l) = w)
    (g : Polynomial (MvPolynomial S ℤ)) (hg : 0 < g.natDegree) (h_loc_18451 : g.eval₂ ι w = 0)
    (stable_subspace_of_commuting_span : ∀ r : Polynomial (MvPolynomial S ℤ), r.eval₂ ι w = 0 →
      r.natDegree < g.natDegree → r = 0)
    (δ : MvPolynomial S ℤ) (h : Fin n → Polynomial (MvPolynomial S ℤ)) (hδ : δ ≠ 0)
    (hh : ∀ i, ι δ * ψ (X i) = (h i).eval₂ ι w) (D : MvPolynomial S ℤ)
    (U B : Polynomial (MvPolynomial S ℤ)) (hD : D ≠ 0)
    (h_loc_2730 : U * g + B * Polynomial.derivative g = Polynomial.C D) :
    ∃ s : LeadingPolynomialData n, s.ValuativeRankOneBounds P := by
  subst hι hw
  have hlo_102 : ∀ p, ψ (linear_substitution_1 lam (adjoin_variable_hom S p)) =
      p.eval₂ (ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
        (ψ (∑ l, C (lam l) * X l)) := by
    intro p
    rw [linear_substitution_adjoin_variable, Polynomial.hom_eval₂]
  have eva_108 : ∀ a, a ≠ 0 → linear_substitution_1 lam (rename_subset_variables S a) ∉ P := by
    intro a ha hmem
    apply ha
    apply hinj
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero]
    rw [← linear_substitution_rename S lam]
    exact (hψ _).mpr hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h_loc_5482 : rename_subset_variables S g.leadingCoeff * X (Fin.last n) ^ g.natDegree +
      adjoin_variable_hom S g.eraseLead = adjoin_variable_hom S g := by
    conv_rhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
    ring
  refine ⟨LeadingPolynomialData.mk lam (Finset.univ \ S) g.natDegree (rename_subset_variables S g.leadingCoeff)
    (adjoin_variable_hom S g.eraseLead) (rename_subset_variables S δ)
    (fun i => adjoin_variable_hom S (h i)) (rename_subset_variables S D) (adjoin_variable_hom S U)
    (adjoin_variable_hom S B), ?_⟩
  unfold LeadingPolynomialData.ValuativeRankOneBounds LeadingPolynomialData.CommonFormallyEtaleHypersurfaceChart LeadingPolynomialData.augmented_integer_poly
    LeadingPolynomialData.successor_variable LeadingPolynomialData.admissible_variable LeadingPolynomialData.coordinate_integrality_condition
  dsimp only
  rw [h_loc_5482]
  refine ⟨⟨hg, fun v wed_100 => renamed_vars_avoid_last_and_complement S _ v wed_100,
    fun v wed_100 => mem_supported.mp (variable_hom_supported S _) wed_100, ?_,
    fun v wed_100 => renamed_vars_avoid_last_and_complement S _ v wed_100,
    fun x _ v wed_100 => mem_supported.mp (variable_hom_supported S _) wed_100,
    fun v wed_100 => renamed_vars_avoid_last_and_complement S _ v wed_100, ?_⟩, ?_, ?_,
    eva_108 _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), eva_108 _ hδ, eva_108 _ hD, ?_⟩
  · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
    · exact (degree_of_adjoin_variable_le S _).trans_lt hlt
    · rw [h0, map_zero, degreeOf_zero]
      exact hg
  · rw [pderiv_adjoin_variable, ← map_mul, ← map_mul, ← map_add, h_loc_2730]
    simp only [adjoin_variable_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · exact (hψ _).mp (by rw [hlo_102]; exact h_loc_18451)
  · intro x _
    apply (hψ _).mp
    rw [map_sub, map_mul, linear_substitution_cast_succ, map_sub, map_mul, hlo_102,
      linear_substitution_rename, ← hh x]
    simp
  · intro f hf exists_weighted_homogeneous_monic_relation hmem
    obtain ⟨r, rfl⟩ := exists_adjoin_variable_of_vars_subset S f hf
    have hr : r.natDegree < g.natDegree :=
      (nat_degree_le_degree_of_adjoin_variable S r).trans_lt exists_weighted_homogeneous_monic_relation
    rw [stable_subspace_of_commuting_span r (by rw [← hlo_102]; exact (hψ _).mpr hmem) hr, map_zero]

private theorem exists_leading_polynomial_data {L : Type} [Field L] [CharZero L]
    (h_loc_18598 : exists_algebraic_linear_generator) (h_loc_20957 : cleared_coordinates_and_derivative_bezout)
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) : ∃ s : LeadingPolynomialData n, s.ValuativeRankOneBounds P := by
  set x : Fin n → L := fun i => ψ (X i) with hx
  have h_loc_18357 : ∀ f, ψ f = aeval x f := by
    have h : ψ = (aeval x).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp [x])
    intro f
    rw [h]
    rfl
  obtain ⟨S, lam, hind, halg, hmem⟩ := h_loc_18598 L n x
  set ι : MvPolynomial S ℤ →+* L :=
    ψ.comp (rename fun i : S => (i : Fin n)).toRingHom with h_arg_7691
  have h_inj_60 : Function.Injective ι := by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hind
    simpa [ι, h_loc_18357, aeval_rename, Function.comp_def] using hab
  set w : L := ∑ i, (lam i : L) * x i with h_arg_5646
  have hw : ψ (∑ l, C (lam l) * X l) = w := by simp [w, x, map_sum]
  have hK : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
      c ∈ Subfield.closure (Set.range ι) := by
    intro c hc
    let F : IntermediateField ℚ L := (Subfield.closure (Set.range ι)).toIntermediateField
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    have hle : IntermediateField.adjoin ℚ (x '' ↑S) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact Subfield.subset_closure ⟨X ⟨i, hi⟩, by simp [ι, x]⟩
    exact hle hc
  let _ : Algebra (MvPolynomial S ℤ) L := ι.toAlgebra
  have h_loc_21496 : IsAlgebraic (MvPolynomial S ℤ) w := by
    obtain ⟨p, hp0, hlo_148⟩ := halg
    obtain ⟨q, tan_101, hqw⟩ := exists_annihilator_of_clear_denominators ι w (p.map (algebraMap _ L))
      (Polynomial.map_ne_zero hp0)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hlo_148)
      fun i => exists_denominator_of_mem_subfield_closure ι
        (by rw [Polynomial.coeff_map]; exact hK _ (p.coeff i).2)
    exact ⟨q, tan_101, by rw [Polynomial.aeval_def]; exact hqw⟩
  have h_mem_1736 : ∀ i,
      x i ∈ Subfield.closure (Set.range (algebraMap (MvPolynomial S ℤ) L) ∪ {w}) := by
    intro i
    have hKG : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
        c ∈ Subfield.closure (Set.range ι ∪ {w}) :=
      fun c hc => Subfield.closure_mono Set.subset_union_left (hK c hc)
    let G : IntermediateField (IntermediateField.adjoin ℚ (x '' ↑S)) L :=
      (Subfield.closure (Set.range ι ∪ {w})).toIntermediateField fun k => hKG _ k.2
    have hle : IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' ↑S)) {w} ≤ G :=
      IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))
    exact hle (hmem i)
  obtain ⟨g, hg, h_loc_18451, h_arg_11152, δ, h, hδ, hh, D, U, B, hD, h_loc_2730⟩ :=
    h_loc_20957 (MvPolynomial S ℤ) L h_inj_60 w h_loc_21496 n x h_mem_1736
  rw [Polynomial.aeval_def] at h_loc_18451
  refine linear_substitution_evaluation_compatibility P ψ hψ S lam ι rfl h_inj_60 w hw g hg h_loc_18451
    (fun r hr hd => h_arg_11152 r (by rw [Polynomial.aeval_def]; exact hr) hd) δ h hδ
    (fun i => ?_) D U B hD h_loc_2730
  have hhi := hh i
  rw [Polynomial.aeval_def] at hhi
  exact hhi

theorem intermediate_field_polynomial_property_4 : field_generation_of_extension_and_descent := by
  intro h_loc_18598 h_loc_20957 n P hP hchar
  have := hP
  let ψ : MvPolynomial (Fin n) ℤ →+* FractionRing (MvPolynomial (Fin n) ℤ ⧸ P) :=
    (algebraMap (MvPolynomial (Fin n) ℤ ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => by
    simp only [ψ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℤ ⧸ P)) :=
    charZero_of_inj_zero fun m hm => by
      have h1 : ψ (C (m : ℤ)) = 0 := by
        rw [show (C (m : ℤ) : MvPolynomial (Fin n) ℤ) = (m : MvPolynomial (Fin n) ℤ) by simp,
          map_natCast]
        exact hm
      exact_mod_cast hchar _ ((hψ _).mp h1)
  exact exists_leading_polynomial_data h_loc_18598 h_loc_20957 P ψ hψ

end w_arith.AbelianHeights_1
