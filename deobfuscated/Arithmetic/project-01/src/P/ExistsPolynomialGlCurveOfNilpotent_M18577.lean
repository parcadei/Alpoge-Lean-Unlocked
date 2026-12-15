module
public import P.EvalWeightedHomogeneousScale_M41776

@[expose] public section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height Module AbcStatement_1 MvPolynomial

private theorem is_algebraic_of_compatible_map {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L]
    [Algebra B L] (f : A →+* B) (hf : Function.Injective f) (hc : ∀ a, algebraMap B L (f a) = algebraMap A L a)
    {x : L} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  have hcomp : (algebraMap B L).comp f = algebraMap A L := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

private theorem is_algebraic_of_intermediate_field_subset {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {E₁ : IntermediateField ℚ L}
    {E₂ : IntermediateField κ L} (h : ∀ x ∈ E₁, x ∈ E₂) {y : L} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  is_algebraic_of_compatible_map
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem is_algebraic_of_subset_field {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S : Subalgebra κ L}
    {E : IntermediateField ℚ L} (h : ∀ x ∈ S, x ∈ E) {y : L} (hy : IsAlgebraic S y) : IsAlgebraic E y :=
  is_algebraic_of_compatible_map
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem is_algebraic_adjoin_mono_2 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S U : Set L}
    (hS : ∀ x ∈ S, x ∈ Set.range (algebraMap κ L) ∨ x ∈ U) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ S) y) : IsAlgebraic (IntermediateField.adjoin κ U) y := by
  have hsub : ∀ x ∈ IntermediateField.adjoin ℚ S, x ∈ IntermediateField.adjoin κ U := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin ℚ S).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin κ U).toSubfield)).mpr ?_ hx'
    rintro _ (⟨q, rfl⟩ | hxS)
    · show algebraMap ℚ L q ∈ IntermediateField.adjoin κ U
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · rcases hS _ hxS with ⟨a, rfl⟩ | hU
      · exact IntermediateField.algebraMap_mem _ a
      · exact IntermediateField.subset_adjoin _ _ hU
  exact is_algebraic_of_intermediate_field_subset hsub hy

private theorem frame_generators_adjoin_top {P : Pair} (𝒰 : Fra_100 P) : IntermediateField.adjoin ℚ (Set.range 𝒰.gen) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← P.integral_comparison_eq, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩

private theorem one_add_log_abs_discriminant_pos (F : Type) [Field F] [NumberField F] : 0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem weighted_scale_pos {P : Pair} {𝒰 : Fra_100 P} {ε ρ : ℝ} (hρ : 0 < ρ) {F : Type} [Field F]
    [NumberField F] {z : FieldValuedPoint P.K F} (wed_100 : 𝒰.coset_condition_genus ε ρ z) : 0 < eval_weighted_homogeneous_scale P z :=
  pos_of_mul_pos_right ((one_add_log_abs_discriminant_pos F).trans_le wed_100.1) hρ.le

private theorem coset_condition_change_genus {P : Pair} {𝒰 : Fra_100 P} {ε ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {F : Type}
    [Field F] [NumberField F] {z : FieldValuedPoint P.K F} (wed_100 : 𝒰.coset_condition_genus ε ρ z) : 𝒰.coset_condition_genus ε ρ' z :=
  ⟨wed_100.1.trans (mul_le_mul_of_nonneg_right hle (weighted_scale_pos hρ wed_100).le), wed_100.2⟩

private def exists_polynomial_gl_curve_of_nilpotent {r e : ℕ} (α : Fin r → Fin (e + 1)) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp] private theorem extended_exponent_apply {r e : ℕ} (α : Fin r → Fin (e + 1)) (j : Fin r) : exists_polynomial_gl_curve_of_nilpotent α j = α j := rfl

private theorem bounded_exponent_map_injective {r e : ℕ} : Function.Injective (exists_polynomial_gl_curve_of_nilpotent : (Fin r → Fin (e + 1)) → Fin r →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private def universal_bounded_polynomial {γ σ : Type} {r : ℕ} (e : ℕ) (T : Fin r → σ) :
    MvPolynomial ((γ ⊕ (Fin r → Fin (e + 1))) ⊕ σ) ℤ :=
  ∑ α : Fin r → Fin (e + 1), X (Sum.inl (Sum.inr α)) * ∏ j, X (Sum.inr (T j)) ^ (α j : ℕ)

private theorem eval_bounded_polynomial_eq_sum {γ σ L : Type} [CommRing L] {r : ℕ} (e : ℕ) (T : Fin r → σ)
    (c : γ ⊕ (Fin r → Fin (e + 1)) → L) (v : σ → L) :
    aeval (Sum.elim c v) (universal_bounded_polynomial (γ := γ) e T) = ∑ α : Fin r → Fin (e + 1), c (Sum.inr α) * ∏ j, v (T j) ^ (α j : ℕ) := by
  simp [universal_bounded_polynomial, map_sum, map_mul, map_prod, map_pow, aeval_X]

private theorem sum_elim_comp_sigma_inclusion {γ γ' σ L : Type} (c : γ ⊕ γ' → L) (w : σ → L) :
    Sum.elim c w ∘ Sum.map Sum.inl id = Sum.elim (c ∘ Sum.inl) w := by
  funext x
  rcases x with j | i <;> rfl

private def generic_point_degree_comparison {L : Type} [Zero L] {r s : ℕ} (u : Fin r → L) : Fin s → L :=
  fun i => if hi : (i : ℕ) < r then u ⟨i, hi⟩ else 0

private theorem extend_comp_cast_le {L : Type} [Zero L] {r s : ℕ} (hrs : r ≤ s) (u : Fin r → L) :
    generic_point_degree_comparison u ∘ Fin.castLE hrs = u := by
  funext j
  simp [generic_point_degree_comparison, Fin.castLE]

private theorem algebraic_dependence_of_relation {κ L : Type} [Field κ] [Field L] [Algebra κ L] {r s e : ℕ}
    (hrs : r ≤ s) (u : Fin r → L) (a : (Fin r → Fin (e + 1)) → κ) (α₀ : Fin r → Fin (e + 1)) (hα : a α₀ ≠ 0)
    (hrel : ∑ α : Fin r → Fin (e + 1), algebraMap κ L (a α) * ∏ j, u j ^ (α j : ℕ) = 0) :
    ¬ AlgebraicIndependent κ (generic_point_degree_comparison (s := s) u) := by
  intro hind
  have hQ : rename (Fin.castLE hrs) (∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (a α)) = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [aeval_rename, extend_comp_cast_le]
    simpa [map_sum, aeval_monomial, Finsupp.prod_fintype] using hrel
  have h_ne_zero_368 := rename_injective _ (Fin.castLE_injective hrs) (hQ.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) κ => p.coeff (exists_polynomial_gl_curve_of_nilpotent α₀)) h_ne_zero_368
  simp [MvPolynomial.coeff_monomial, bounded_exponent_map_injective.eq_iff] at hcoeff
  exact hα hcoeff

private theorem algebraic_exchange_mod_ideal (exchange : absolute_height_hypothesis) {γ σ : Type} {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)}
    {h₂ : MvPolynomial (γ ⊕ σ) ℤ} {r s e : ℕ} (hrs : r ≤ s) (T : Fin r → σ)
    (halg : ∀ (L : Type) [Field L] [CharZero L] (v' : γ ⊕ σ → L), (∀ f ∈ I, aeval v' f = 0) → aeval v' h₂ ≠ 0 →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ Sum.map id T))) (v' i))
    (α₀ : Fin r → Fin (e + 1)) :
    ideal_elimination_condition (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {universal_bounded_polynomial (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) s := by
  intro L _ _ c w hon T'
  obtain ⟨hI', eva_108⟩ := hon
  have hsub : ∀ f ∈ I, aeval (Sum.elim (c ∘ Sum.inl) w) f = 0 := by
    intro f hf
    have := hI' _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    rwa [aeval_rename, sum_elim_comp_sigma_inclusion] at this
  rw [map_mul, aeval_rename, sum_elim_comp_sigma_inclusion, aeval_X] at eva_108
  have h_loc_9568 := left_ne_zero_of_mul eva_108
  have hα : c (Sum.inr α₀) ≠ 0 := right_ne_zero_of_mul eva_108
  have hrel := hI' _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  rw [eval_bounded_polynomial_eq_sum] at hrel
  have h_loc_1699 := halg L (Sum.elim (c ∘ Sum.inl) w) hsub h_loc_9568
  have ht : ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (generic_point_degree_comparison (s := s) (w ∘ T)) :=
    algebraic_dependence_of_relation hrs (w ∘ T)
      (fun α => ⟨c (Sum.inr α), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩) α₀
      (fun h0 => hα (by have := congrArg Subtype.val h0; exact this)) hrel
  refine exchange (IntermediateField.adjoin ℚ (Set.range c)) L s (generic_point_degree_comparison (w ∘ T)) (w ∘ T') ht fun i => ?_
  have hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim (c ∘ Sum.inl) w ∘ Sum.map id T)))
      (w (T' i)) := h_loc_1699 (Sum.inr (T' i))
  refine is_algebraic_adjoin_mono_2 ?_ hy
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inl ⟨⟨c (Sum.inl j), IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩⟩, rfl⟩
  · exact Or.inr ⟨Fin.castLE hrs j, congrFun (extend_comp_cast_le hrs (w ∘ T)) j⟩

theorem number_field_absolute_value_bound_5 : absolute_value_degree_of_admissible_degrees := by
  intro point is_algebraic_of_is_integral_adjoin exchange tangent_finrank_eq_trdeg_of_adjoin_eq_top 𝒟 relation P 𝒰 ε hε s below γ _ I h hprime hdom hh hlo_133
  classical
  obtain ⟨Φ, c, ι, T, hκ, hT, htop, hI⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top P.K γ 𝒰.sta_100 𝒰.gen (frame_generators_adjoin_top 𝒰) I hprime hdom
  have hs : Φ.s ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ Φ.s := by omega
    have hon : polynomial_congruence_mod_ideal I h c (ι ∘ 𝒰.gen) := ⟨fun f hf => (hI f).mpr hf, fun h0 => hh ((hI h).mp h0)⟩
    have hb := Φ.basis.1.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    rw [hκ, hT] at hb
    exact hlo_133 Φ.K c (ι ∘ 𝒰.gen) hon (T ∘ Fin.castLE hle) hb
  obtain ⟨G₀, G, e, hrel⟩ := relation P 𝒰 ε hε γ Φ c ι (𝒰.gen ∘ T) hκ hT htop
  obtain ⟨h₁, hh₁, hspec⟩ := point Φ.K (γ ⊕ 𝒰.sta_100) (Sum.elim c (ι ∘ 𝒰.gen)) htop G
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)))
      (Sum.elim c (ι ∘ 𝒰.gen) i) := by
    intro i
    have h_loc_15537 : IntermediateField.adjoin ℚ (Set.range c) ≤
        IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
    have hle : (Algebra.adjoin Φ.κ (Set.range Φ.T)).toSubring ≤
        (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T))).toSubalgebra.toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · have ha : (a : Φ.K) ∈ IntermediateField.adjoin ℚ (Set.range c) := by
          rw [← hκ]
          exact a.2
        exact h_loc_15537 ha
      · rw [hT]
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
    exact is_algebraic_of_subset_field (fun x hx => hle hx) (Φ.basis.isAlgebraic.isAlgebraic _)
  obtain ⟨h₂, hh₂, h_loc_4158⟩ :=
    is_algebraic_of_is_integral_adjoin Φ.K (γ ⊕ 𝒰.sta_100) (γ ⊕ Fin Φ.s) (Sum.elim c (ι ∘ 𝒰.gen)) (Sum.map id T) halg
  have extended_function_family : ∀ α₀ : Fin Φ.s → Fin (e + 1), 𝒰.standard_monomial_relation_1 𝒟 ε
      (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {universal_bounded_polynomial (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) := fun α₀ =>
    below (γ ⊕ (Fin Φ.s → Fin (e + 1))) _ _ (algebraic_exchange_mod_ideal exchange hs T
      (fun L _ _ v' hI' eva_108 => h_loc_4158 L v' (fun f hf => hI' f ((hI f).mp hf)) eva_108) α₀)
  choose h_arg_4547 h_arg_3952 using extended_function_family
  refine ⟨h₁ * h₂, fun hmem => ?_, ?_⟩
  · have := (hI _).mpr hmem
    rw [map_mul] at this
    exact mul_ne_zero hh₁ hh₂ this
  refine ⟨G₀ ∪ Finset.univ.biUnion h_arg_4547, fun d hd => ?_⟩
  choose h_arg_3953 h_arg_12950 h_loc_19712 using fun α₀ => h_arg_3952 α₀ d hd
  have eva_108 : (Finset.univ : Finset (Fin Φ.s → Fin (e + 1))).Nonempty := Finset.univ_nonempty
  have hη : 0 < Finset.univ.inf' eva_108 h_arg_3953 := (Finset.lt_inf'_iff eva_108).mpr fun α₀ _ => h_arg_12950 α₀
  obtain ⟨ρ₁, h_le_7006, h_loc_22248⟩ := hrel d hd _ hη
  have hρ : 0 < min ρ₁ (Finset.univ.inf' eva_108 h_arg_3953) := lt_min h_le_7006 hη
  refine ⟨_, hρ, fun F _ _ hF z₀ c' hG hc hon h_arg_10105 => ?_⟩
  have eval_weighted_homogeneous_smul_1 := weighted_scale_pos hρ h_arg_10105
  obtain ⟨h_arg_10337, h_arg_14313⟩ := hon
  rw [map_mul] at h_arg_14313
  have h_loc_15711 := left_ne_zero_of_mul h_arg_14313
  have h_loc_23095 := right_ne_zero_of_mul h_arg_14313
  obtain ⟨z, h_loc_9730, hz⟩ :=
    hspec F (Sum.elim c' fun i => z₀.val (𝒰.gen i)) (fun f hf => h_arg_10337 f ((hI f).mp hf)) h_loc_15711
  have bounded_integral_weighted_coeff : ∀ j, ht (z.val (c j)) ≤ ρ₁ * eval_weighted_homogeneous_scale P z₀ := by
    intro j
    have h_loc_114 : z.val (c j) = c' j := hz (Sum.inl j)
    rw [h_loc_114]
    exact (hc j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) eval_weighted_homogeneous_smul_1.le)
  obtain ⟨H, hH, exists_weighted_homogeneous_monic_relation, hcoeff, h_loc_9833⟩ := h_loc_22248 F hF z₀ z (fun g hg => hG g (Finset.mem_union_left _ hg)) h_loc_9730
    (fun i => hz (Sum.inr i)) bounded_integral_weighted_coeff (coset_condition_change_genus hρ (min_le_left _ _) h_arg_10105)
  have hbound : ∀ m ∈ H.support, ∀ j, m j < e + 1 := fun m hm j =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree H j).trans exists_weighted_homogeneous_monic_relation))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hH
  let α₀ : Fin Φ.s → Fin (e + 1) := fun j => ⟨m j, hbound m (mem_support_iff.mpr hm) j⟩
  have hα₀ : exists_polynomial_gl_curve_of_nilpotent α₀ = m := by
    ext j
    simp [α₀]
  have h_le_4827 : Finset.univ.inf' eva_108 h_arg_3953 ≤ h_arg_3953 α₀ := Finset.inf'_le _ (Finset.mem_univ α₀)
  let c'' : γ ⊕ (Fin Φ.s → Fin (e + 1)) → F := Sum.elim c' fun α => H.coeff (exists_polynomial_gl_curve_of_nilpotent α)
  refine h_loc_19712 α₀ F hF z₀ c''
    (fun g hg => hG g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α₀, Finset.mem_univ _, hg⟩))) ?_ ⟨?_, ?_⟩
    (coset_condition_change_genus hρ ((min_le_right _ _).trans h_le_4827) h_arg_10105)
  · rintro (j | α)
    · exact (hc j).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h_le_4827) eval_weighted_homogeneous_smul_1.le)
    · exact (hcoeff _).trans (mul_le_mul_of_nonneg_right h_le_4827 eval_weighted_homogeneous_smul_1.le)
  ·
    have h_loc_16434 : (fun i => z.val (Φ.T i)) = fun j => z₀.val (𝒰.gen (T j)) := by
      funext j
      rw [hT]
      exact hz (Sum.inr (T j))
    rw [h_loc_16434, eval_eq'] at h_loc_9833
    have hsupp : H.support ⊆ Finset.univ.image (exists_polynomial_gl_curve_of_nilpotent : (Fin Φ.s → Fin (e + 1)) → Fin Φ.s →₀ ℕ) := by
      intro m hm
      refine Finset.mem_image.mpr ⟨fun j => ⟨m j, hbound m hm j⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_image (fun a _ b _ hab => bounded_exponent_map_injective hab)] at h_loc_9833
    have exists_det_difference_representation : I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {universal_bounded_polynomial (γ := γ) e T} ≤
        RingHom.ker (aeval (Sum.elim c'' fun i => z₀.val (𝒰.gen i))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename, sum_elim_comp_sigma_inclusion]
        exact h_arg_10337 f hf
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, eval_bounded_polynomial_eq_sum]
        simpa [c''] using h_loc_9833
    exact fun f hf => exists_det_difference_representation hf
  · rw [map_mul, aeval_rename, sum_elim_comp_sigma_inclusion, aeval_X]
    refine mul_ne_zero h_loc_23095 ?_
    show H.coeff (exists_polynomial_gl_curve_of_nilpotent α₀) ≠ 0
    rw [hα₀]
    exact hm

end w_arith.V.has_negligible_height
