import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.PolynomialRelationCondition_M15334

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem
open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem

namespace polynomial_relation_of_dedekind_hypotheses
open MvPolynomial

section
variable {σ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem bounded_pderiv_3 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename_of_le {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) :
    Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem total_degree_pderiv_le_of_le_succ (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem pderiv_ne_zero_of_support {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem aeval_ne_zero_of_total_degree_zero {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem exists_polynomial_of_sized {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → Bounded_1 c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, Bounded_1 (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP exists_weighted_homogeneous_monic_relation _ hz
    exact absurd hz (aeval_ne_zero_of_total_degree_zero z hP (Nat.le_zero.mp exists_weighted_homogeneous_monic_relation))
  | succ k ih =>
    intro c P hP exists_weighted_homogeneous_monic_relation hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, effective_form_bound_mono (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (aeval_ne_zero_of_total_degree_zero z hP h0)
      · have h_loc_23187 := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at h_loc_23187
        obtain ⟨m, hm, i, hmi⟩ := h_loc_23187
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, h_ne_zero_1135⟩ := ih (2 * c) (pderiv i P) (pderiv_ne_zero_of_support hi)
          (total_degree_pderiv_le_of_le_succ i P k exists_weighted_homogeneous_monic_relation) (bounded_pderiv_3 hb i) (h i)
        refine ⟨Q, ?_, hQz, h_ne_zero_1135⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem rat_func_relation_eq_zero {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem alg_of_size_comp_equiv {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : Alg_102 g y x) : Alg_102 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    bounded_rename_of_le hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem independent_specialization_height_estimate (lift : independent_specialization) (h_arg_4203 : coordinate_condition_of_specialization) (dual : FieldExtensionData.valuation_compatibility_with_absolute_values)
    (ext : FieldExtensionData.absolute_value_valuation_condition_1) {G : ℕ → ℕ} (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_lt_505 : ρ 0 = X 0) (h_le_5827 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded_1 b (ρ i)) (het : polynomial_coordinate_family_condition T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : CharZeroCoordinateData d, X.Inv_100 (G b) X.y ∧ Specialises_1 X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, house_zero_2, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have h_loc_234 := h_arg_4203 (Fin (d + 2)) K F T ρ w y hspec house_zero_2 het
  have log_height_le_of_size_bound := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb h_loc_234
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let ThetaTransformationLaw : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have h_finite_34 : Function.Injective ThetaTransformationLaw := fun a b h => e.injective (Subtype.ext h)
  have h_linIndep_14 : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have h_inj_21 : AlgebraicIndependent ℚ (w ∘ ThetaTransformationLaw) := h_linIndep_14
  have h_loc_20439 : ∀ l, Alg_102 (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => alg_of_size_comp_equiv (y := fun t : T => w t) e (log_height_le_of_size_bound l)
  have hsz' : ∀ l, Alg_102 (G b) (w ∘ ThetaTransformationLaw) (w l) := h_loc_20439
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [h_lt_505] using house_zero_2 0 h0
  have hw1 : w 1 = 1 := by
    have := house_zero_2 1 h1
    rw [h_le_5827] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ ThetaTransformationLaw))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ ThetaTransformationLaw)) :=
      AlgebraicIndependent.option_iff.mpr ⟨h_inj_21, hna⟩
    exact hH (rat_func_relation_eq_zero hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ ThetaTransformationLaw) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨h_inj_21, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ ThetaTransformationLaw))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ ThetaTransformationLaw) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, h_arg_12330⟩ := dual K ⊥ (Fin T.card) (w ∘ ThetaTransformationLaw) hbot
  have h_loc_1932 : ∀ i j, D i (w (ThetaTransformationLaw j)) = if i = j then 1 else 0 := h_arg_12330
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ ThetaTransformationLaw) j)) hc
    simpa [h_loc_1932] using this
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ ThetaTransformationLaw) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ ThetaTransformationLaw) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [h_loc_1932]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_loc_9202 : rational_derivation_coordinate_condition (Module.Basis.mk hli commuting_matrix_polynomial_relation) (w ∘ ThetaTransformationLaw) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact h_arg_12330 i j
  let X : CharZeroCoordinateData d := CharZeroCoordinateData.mk K T.card w ThetaTransformationLaw (Module.Basis.mk hli commuting_matrix_polynomial_relation) hinj hw0 hw1 htop hbasis h_loc_9202
  refine ⟨X, ?_, hspec, fun j => (e j).2, h_finite_34⟩
  show d + 2 ≤ G b ∧ ∀ i, Alg_102 (G b) (w ∘ ThetaTransformationLaw) (w i)
  exact ⟨hdb.trans (hG.weight_lt_of_boundary_bound b).le, hsz'⟩


theorem specialization_of_radial_contraction (lift : independent_specialization) (h_arg_4203 : coordinate_condition_of_specialization) (dual : FieldExtensionData.valuation_compatibility_with_absolute_values)
    (ext : FieldExtensionData.absolute_value_valuation_condition_1) {G : ℕ → ℕ} (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (con_105 : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_lt_505 : ρ 0 = X 0) (h_le_5827 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded_1 b (ρ i)) (het : polynomial_coordinate_family_condition T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : CharZeroCoordinateData d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.Inv_100 s X.y ∧ Specialises_1 X.y y ∧
      ¬ Exceptional_1 (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, Bounded_1 (G^[12] b) (ρ' i)) ∧
        polynomial_coordinate_family_condition (T.erase t) ρ' y := by
  obtain ⟨X, extended_function_family, hspec, hT, hTi⟩ :=
    independent_specialization_height_estimate lift h_arg_4203 dual ext hG exists_bihomogeneous_coordinates hy h_lt_505 h_le_5827 h0 h1 hb het (con_105.trans hgb)
  have h_loc_102 : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : Exceptional_1 (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, h_loc_24104, h_loc_9833⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      exists_polynomial_of_sized (y ∘ X.T) (G^[10] b) (G^[10] b) H hH h_loc_24104.1 h_loc_24104 h_loc_9833
    have h_loc_15676 : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.mat_101 (hG.two_pow_succ_le_of_scale_separation le_rfl) (hG.up le_rfl (by norm_num))
    have h_ne_zero_207 : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h_ne_zero_207, h_lt_505]
    · rw [Function.update_of_ne hne1, h_le_5827]
    · intro i hi
      by_cases exists_strip_exp_power : i = X.T j
      · subst exists_strip_exp_power
        rw [Function.update_self]
        exact effective_form_bound_mono h_loc_15676 (bounded_rename_of_le hQb _)
      · rw [Function.update_of_ne exists_strip_exp_power]
        exact effective_form_bound_mono (hG.le_iterate_of_growth 12 b)
          (hb i fun h_mem_2404 => hi (Finset.mem_erase.mpr ⟨exists_strip_exp_power, h_mem_2404⟩))
    · constructor
      · intro i hi
        by_cases exists_strip_exp_power : i = X.T j
        · subst exists_strip_exp_power
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne exists_strip_exp_power]
          exact het.1 i fun h_mem_2404 => hi (Finset.mem_erase.mpr ⟨exists_strip_exp_power, h_mem_2404⟩)
      · intro v wed_100 hsum
        have h_loc_19716 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at h_loc_19716
        have h_loc_5629 : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases h_loc_4601 : l ∈ T
          · rw [wed_100 l (Finset.mem_erase.mpr ⟨hl, h_loc_4601⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact h_loc_4601 (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => h_loc_5629 l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at h_loc_19716
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp h_loc_19716 with h | h
          · exact h
          · exact absurd h hj
        have h_loc_17048 : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact wed_100 l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v h_loc_17048 fun i hi => ?_
        have exists_strip_exp_power : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne exists_strip_exp_power] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.weight_lt_of_boundary_bound b).le, h_loc_102.le, extended_function_family, hspec, ?_⟩
    rwa [h_loc_102]

theorem exists_residue_derivation_bounds (lift : independent_specialization) (h_arg_4203 : coordinate_condition_of_specialization) (dual : FieldExtensionData.valuation_compatibility_with_absolute_values)
    (ext : FieldExtensionData.absolute_value_valuation_condition_1) {G : ℕ → ℕ} (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (con_105 : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, Bounded_1 b (ρ i)) → polynomial_coordinate_family_condition T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : CharZeroCoordinateData d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.Inv_100 s X.y ∧
        Specialises_1 X.y y ∧ ¬ Exceptional_1 (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm h_lt_505 h_le_5827 h0 h1 hb het hgb
    rcases specialization_of_radial_contraction lift h_arg_4203 dual ext hG exists_bihomogeneous_coordinates hy con_105 h_lt_505 h_le_5827 h0 h1 hb het hgb with
      ⟨s, X, h_loc_21736, h2', h_loc_24669, h_loc_2751, h_le_825⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, h_loc_21736, h2', h_loc_24669, h_loc_2751, h_le_825⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm h_lt_505 h_le_5827 h0 h1 hb het hgb
    rcases specialization_of_radial_contraction lift h_arg_4203 dual ext hG exists_bihomogeneous_coordinates hy con_105 h_lt_505 h_le_5827 h0 h1 hb het hgb with
      ⟨s, X, h_loc_21736, h2', h_loc_24669, h_loc_2751, h_le_825⟩ | ⟨t, ρ', ht, h_loc_12009, h_loc_4250, hb', h_loc_21322⟩
    · exact ⟨s, X, h_loc_21736, h2'.trans (hG.iterate_le_size_add_mul (by omega) le_rfl), h_loc_24669, h_loc_2751, h_le_825⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, h_loc_21736, h2', h_loc_24669, h_loc_2751, h_le_825⟩ := ih (G^[12] b) (T.erase t) ρ' hcard h_loc_12009 h_loc_4250
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        h_loc_21322 (hgb.trans (hG.le_iterate_of_growth 12 b))
      refine ⟨s, X, h_loc_21736, h2'.trans ?_, h_loc_24669, h_loc_2751, h_le_825⟩
      rw [← Function.iterate_add_apply]
      exact hG.iterate_le_size_add_mul (by omega) le_rfl

end polynomial_relation_of_dedekind_hypotheses

theorem polynomial_relation_of_dedekind_hypotheses : number_field_height_bound_condition := by
  intro lift h_arg_4203 dual ext G hG exists_bihomogeneous_coordinates g d F _ _ y con_105 hy hy0 hy1
  have hei_103 : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let adjoint_relation_of_local_coordinates : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let family_projection_1 : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have adj_101 : ∀ i, i ∉ adjoint_relation_of_local_coordinates ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [adjoint_relation_of_local_coordinates, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_ne_zero_1262 : family_projection_1 0 = MvPolynomial.X 0 := by simp [family_projection_1]
  have h_le_7990 : family_projection_1 1 = MvPolynomial.X 1 - 1 := by simp [family_projection_1, hei_103.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have analytic_polynomial_condition_of_special_linear : ∀ i ∉ adjoint_relation_of_local_coordinates, Bounded_1 g (family_projection_1 i) := by
    intro i hi
    have L := bombieri_lang_height_conjecture_holds_1 (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (adj_101 i).mp hi with rfl | rfl
    · rw [h_ne_zero_1262]
      exact polynomial_relation_of_dedekind_hypotheses.effective_form_bound_mono (by omega) (L.2.2.1 0)
    · rw [h_le_7990, hX1]
      have L2 := bombieri_lang_height_conjecture_holds_1 (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact polynomial_relation_of_dedekind_hypotheses.effective_form_bound_mono (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have h_loc_22058 : polynomial_coordinate_family_condition adjoint_relation_of_local_coordinates family_projection_1 y := by
    constructor
    · intro i hi
      rcases (adj_101 i).mp hi with rfl | rfl
      · rw [h_ne_zero_1262, MvPolynomial.aeval_X]
        exact hy0
      · rw [h_le_7990]
        simp [hy1]
    · intro v wed_100 hsum
      have e0 := hsum 0 ((adj_101 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((adj_101 1).mpr (Or.inr rfl))
      rw [h_ne_zero_1262] at e0
      rw [h_le_7990] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases hlo_200 : l = 0
      · rw [hlo_200]
        exact e0
      · by_cases level_ne_one : l = 1
        · rw [level_ne_one]
          exact e1
        · exact wed_100 l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_200, level_ne_one⟩))
  have hcard : adjoint_relation_of_local_coordinates.card ≤ d + 2 := by
    simpa using Finset.card_le_univ adjoint_relation_of_local_coordinates
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := polynomial_relation_of_dedekind_hypotheses.exists_residue_derivation_bounds lift h_arg_4203 dual ext hG exists_bihomogeneous_coordinates hy con_105
    (d + 2) g adjoint_relation_of_local_coordinates family_projection_1 hcard h_ne_zero_1262 h_le_7990 (fun h => ((adj_101 0).mpr (Or.inl rfl)) h)
    (fun h => ((adj_101 1).mpr (Or.inr rfl)) h) analytic_polynomial_condition_of_special_linear h_loc_22058 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.iterate_le_jump_2 ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := con_105.trans (hG.le_iterate_of_growth 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.third_iterate_lower_bound g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.mat_101 c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.lev_100 p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
