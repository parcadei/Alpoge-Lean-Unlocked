module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.ParametricPolynomialPresentation

private theorem add_two_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b := by
  have := add_two_sq_le_window hG b; nlinarith

private theorem growth_iterate_monotone {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (prime_power_window_bounds_1 hG _))

private theorem alg_111 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem sized_mono {g g' : ℕ} (hg : g ≤ g') {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized_1 g X y c w) : Sized_1 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => alg_111 hg (hS.size.1 j),
    fun l => alg_111 hg (hS.size.2.1 l), fun i => alg_111 hg (hS.size.2.2 i)⟩

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [FieldValuedPoint.val, hx]

private theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hx', val_eq_hom_of_mem z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]; exact map_one z.φ

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]; exact map_zero z.φ

private theorem specialization_bound_of_alg_size {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := residue_congr_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at this
  exact one_ne_zero this

private theorem derivation_jacobian_apply {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : der_108 d u = FieldExtensionData.der_117 d u := by
  unfold der_108 FieldExtensionData.der_117
  rw [← Matrix.det_transpose]; rfl


private theorem algebraic_independence_exchange {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem top_fg_of_finite_generators {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (wed_100 : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := wed_100 ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem derivation_mem_span_of_vanishes (ext : FieldExtensionData.absolute_value_valuation_condition_1) (X : FieldWithFinitelyGeneratedSubfield) (E : Derivation ℚ X.K X.K)
    (hE : FieldExtensionData.derivation_relation X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem size_bound_of_injective_selection {G : ℕ → ℕ} (hD : number_field_bound_condition_5 G) {g h : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized_1 g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, Alg_102 h y (d (c (j b)))) (h_loc_24193 : ∀ i, Alg_102 h y (d (X.T i))) (x : X.K)
    (hx : Alg_102 h y x) : Alg_102 (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : FieldWithFinitelyGeneratedSubfield :=
    { K := X.K, κ := gen (c ∘ j),
      local_field_condition_5 := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := top_fg_of_finite_generators _ _ hS.top, s := X.s, T := X.T, basis := algebraic_independence_exchange _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : Sized_1 h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => alg_111 (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [alg_111 (by omega) (hS.size.1 l), alg_111 (by omega) (hS.size.2.1 l)],
        fun i => alg_111 (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc h_loc_24193 x hx

set_option maxHeartbeats 1000000 in
theorem absolute_value_bound_holds_1 : jacobian_comparison_of_lift := by
  intro choice h_arg_4642 minor ext G G' hL exists_bihomogeneous_coordinates hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n aev_100 T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have hlo_167 : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (prime_power_window_bounds_1 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (prime_power_window_bounds_1 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (growth_iterate_monotone hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [val_100]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact alg_111 h1 (alg_103 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n aev_100 T₀ hT
  obtain ⟨h_mem_1466, h_loc_22492, -⟩ := exists_bihomogeneous_coordinates
  let E : FinitelyIndexedField := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, Alg_102 h y a → Alg_102 h y b → Alg_102 (G h) y (a * b) :=
    fun ha hb => (h_mem_1466 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, Alg_102 h y a → Alg_102 (G h) y a⁻¹ :=
    fun ha => (h_mem_1466 E _ _ _ ha ha).2.2.2.1
  have dif_105 : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, Alg_102 h y (M a b)) → Alg_102 (G h) y M.det :=
    fun M hc hM => (h_loc_22492 E _ _).2 M hc hM
  have height_linear_forms_le : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → Alg_102 h y a → Alg_102 h' y a :=
    fun hh ha => alg_111 hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → Alg_102 h y (0 : X.K) := fun hh => alg_111 hh (zero_alg_of_size y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → Alg_102 h y (1 : X.K) := fun hh => alg_111 hh (alg_103 y)
  have c1 := hlo_167 (g + 2)
  have c2 := hlo_167 (G (g + 2))
  have curve_point_vanishing_of_fiber_hypotheses := hlo_167 (G (G (g + 2)))
  have integer_ring_criterion_of_saturation := hlo_167 (G (G (G (g + 2))))
  have curve_point_bound_of_auxiliary_bounds := hlo_167 (G (G (G (G (g + 2)))))
  have valuation_extension_of_approximation := hlo_167 (G (G (G (G (G (g + 2))))))
  have polynomial_reduction_of_finite_count := hlo_167 (G (G (G (G (G (G (g + 2)))))))
  have polynomial_criterion_of_valuation_bounds := hlo_167 (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : Sized_1 (g + 2) X y c w := sized_mono (by omega) hS
  have hne_103 : ∀ i x, Alg_102 (g + 2) y x → Alg_102 (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := add_two_sq_le_window hG (g + 2); nlinarith
  have h_loc_5722 : ∀ a x, Alg_102 (G (g + 2)) y x → Alg_102 (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine size_bound_of_injective_selection hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have has_deriv_at_radial_eval : ∀ (q : Fin k ⊕ Fin X.s) x, Alg_102 (g + 2) y x →
      Alg_102 (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact h_loc_5722 q x (height_linear_forms_le (by omega) hx)
    · exact height_linear_forms_le (by omega) (hne_103 q x hx)
  have wed_100 : ∀ a i, Alg_102 (g + 2) y (ι (u a i)) := fun a i => height_linear_forms_le (by omega) (hu a i)
  have h_loc_576 : ∀ q a i, Alg_102 (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (height_linear_forms_le (by omega) (has_deriv_at_radial_eval q _ (wed_100 a i))) (hinv (height_linear_forms_le (by omega) (wed_100 a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have h_loc_8800 : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      Alg_102 (G (G (G (G (G (g + 2)))))) y (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => dif_105 _ (by simp; omega) fun i i' => h_loc_576 (.inr i') a (e (B' i))
  have h_loc_12449 : ∀ a, Alg_102 (G (G (G (G (G (g + 2)))))) y (FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => dif_105 _ (by simp; omega) fun i i' => h_loc_576 i' a (e i)
  have h_le_4739 : ∀ a, FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (der_108 aev_100 (u a)) :=
    fun a => by rw [derivation_jacobian_apply]; exact hcon (u a)
  have h_loc_12721 : ∀ a B' B₀, Alg_102 (G (G (G (G (G (G (G (g + 2)))))))) y
      (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (height_linear_forms_le (by omega) (h_loc_8800 a B')) (hinv (h_loc_8800 a B₀))
  have hρ : ∀ a B₀, Alg_102 (G (G (G (G (G (G (G (g + 2)))))))) y
      (FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (height_linear_forms_le (by omega) (h_loc_12449 a)) (hinv (h_loc_8800 a B₀))
  have hψs : Alg_102 (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have h_loc_24658 : ψ = FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (der_108 aev_100 (u a₀)))⁻¹ := by
      rw [h_le_4739, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [h_loc_24658]; exact hmul (height_linear_forms_le (by omega) (h_loc_12449 a₀)) (hinv (height_linear_forms_le (by omega) (hlj a₀).2))
  have ten_101 : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have h_loc_13832 : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, subgroup_growth_condition (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : FieldValuedPoint X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ B') / FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ B') /
          FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := h_arg_4642 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' hle_121 => derivation_mem_span_of_vanishes ext X E' hle_121)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, h_finite_53, h_arg_2137, h_le_6888⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀))
      (FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => height_linear_forms_le (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => h_loc_12721 a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, h_finite_53, fun x hx => hS.base ▸ h_arg_2137 x hx, ?_⟩
    intro _ F _ z hSA hyA h_le_5125 v r hr h_loc_24510 hyv
    exact h_le_6888 F z hSA hyA h_le_5125 v r hr h_loc_24510 hyv
  choose Sf h_finite_53 h_arg_2137 h_le_6888 using h_loc_13832
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := add_two_sq_le_window hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) ten_101
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (der_108 aev_100 (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (FieldExtensionData.der_117 X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have h_le_2444 : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (h_finite_53 p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have spe_100 := Finset.card_union_le S I₀
    have hsq := add_two_sq_le_window hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have h_loc_14038 : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have h_le_2943 : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) h_loc_14038
    nlinarith
  have polynomial_elimination_of_local_criteria := hlo_167 (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, Alg_102 (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact height_linear_forms_le (by omega) ((h_finite_53 p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact height_linear_forms_le (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact height_linear_forms_le (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact height_linear_forms_le (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact height_linear_forms_le (by omega) (h_loc_8800 p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact height_linear_forms_le (by omega) (hinv (h_loc_8800 p.1 p.2))
  have h_le_4422 : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans h_le_4422, fun x hx => height_linear_forms_le h_le_4422 (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact h_arg_2137 p x hp
  have h_loc_23242 : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have h_mem_1945 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have h_loc_1934 : ∀ a, ι (der_108 aev_100 (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have h_le_8298 : ∀ a B', FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have h_mem_1571 : ∀ a B', (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨specialization_bound_of_alg_size z h_loc_23242 h_mem_1945 hψ, fun v r hr h_loc_24510 a => ?_⟩
  have hfne : FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [h_le_4739]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have h_loc_8439 : z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := specialization_bound_of_alg_size z (h_le_8298 a B₀) (h_mem_1571 a B₀) hB₀
  have hpos : 0 < v (z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos h_loc_8439
  have h_le_1793 : ∀ B', FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (h_le_8298 a B') (h_mem_1571 a B₀)
  have hfA : FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [h_le_4739]; exact z.A.mul_mem h_loc_23242 (h_loc_1934 a)
  have h_le_5125 : FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_mem_1571 a B₀)
  have hrv : ∀ B', v (z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') /
      FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, place_val_zero, map_zero]; exact zero_le_one
    · have hmul' : FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀) *
          FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀) = FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', residue_congr_mul z (h_le_1793 B') (h_le_8298 a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := h_le_6888 (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) h_le_1793 h_le_5125 v r hr
    (fun x hx => h_loc_24510 x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have hlo_102 : z.val ψ * z.val (ι (der_108 aev_100 (u a))) =
      z.val (FieldExtensionData.der_117 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (FieldExtensionData.der_117 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← residue_congr_mul z h_loc_23242 (h_loc_1934 a), ← residue_congr_mul z h_le_5125 (h_le_8298 a B₀), div_mul_cancel₀ _ hB₀, h_le_4739]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [derivation_jacobian_apply]; exact h_loc_8439
  · rw [hlo_102, map_mul, derivation_jacobian_apply]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [hlo_102, map_mul, derivation_jacobian_apply]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end w_arith.V.EffectiveForm_1.Field
