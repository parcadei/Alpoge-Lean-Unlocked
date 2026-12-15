import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ConeConditionOfPrimeWindows_M71663
import P.ExistsExtremaOfBoundedZpow_M54936
import P.ExistsBoundedStabilizerLift_M83854
import P.EllipticRelationDescent_M47671

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1

namespace AnalyticFieldExtensions_2.IntegralGenerator

noncomputable section

theorem algebraic_root_degree_bound {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have h_ne_zero_1206 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', h_ne_zero_1206, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := EllipticFunctionArithmetic.C.WeierstrassPolynomials.finite_conjugates_of_integral_tuple K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') h_ne_zero_1206

theorem exists_extrema_of_bounded_zpow {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have projection_intertwines_matrix : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have exi_115 : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have h_loc_17364 : IsIntegral E (α : ℂ) := ⟨_, projection_intertwines_matrix, by rw [← Polynomial.aeval_def]; exact exi_115⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional h_loc_17364, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank h_loc_17364]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ exi_115) projection_intertwines_matrix.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem exists_polynomial_lift_of_coeff_mem {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem polynomial_relation_of_independent_subfamily (shifted_commutator_sandwich_eq_zero L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {scalar_extension_condition_1 : Type} (g : scalar_extension_condition_1 → Fin n)
    (hind : AlgebraicIndependent shifted_commutator_sandwich_eq_zero fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (hne_106 : G ≠ 0) (hk : ∀ m, G.coeff m ∈ shifted_commutator_sandwich_eq_zero) (hL : ∀ m, G.coeff m ∈ L)
    (wed_100 : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, eq_zero_of_rat_mul_integral⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [eq_zero_of_rat_mul_integral j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have h_le_4646 : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [eq_zero_of_rat_mul_integral j h1 h2]; exact zero_mem _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option scalar_extension_condition_1 → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have h_loc_306 : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases wed_100 j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' h_loc_306
    have h_mem_811 : ∀ m, Q.coeff m ∈ shifted_commutator_sandwich_eq_zero := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := exists_polynomial_lift_of_coeff_mem shifted_commutator_sandwich_eq_zero h_mem_811
    let φ : MvPolynomial scalar_extension_condition_1 shifted_commutator_sandwich_eq_zero →ₐ[shifted_commutator_sandwich_eq_zero] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option scalar_extension_condition_1) shifted_commutator_sandwich_eq_zero →ₐ[shifted_commutator_sandwich_eq_zero] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft shifted_commutator_sandwich_eq_zero scalar_extension_condition_1).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial scalar_extension_condition_1 shifted_commutator_sandwich_eq_zero →+* ℂ) (optionEquivLeft shifted_commutator_sandwich_eq_zero scalar_extension_condition_1 Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft shifted_commutator_sandwich_eq_zero scalar_extension_condition_1 Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial scalar_extension_condition_1 shifted_commutator_sandwich_eq_zero →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft shifted_commutator_sandwich_eq_zero scalar_extension_condition_1).injective (by rw [h1, map_zero])
    exact hne_106 (by rw [← hQ, h2, map_zero, map_zero])
  · rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (h_le_4646 i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have h_loc_18471 : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases wed_100 i h_loc_18471 with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem intermediate_field_of_derivative_condition (h_arg_7991 : ContinuousDifferentiability_1.bounded_complex_self_relation) : non_cm_polynomial_relation_index_bound := by
  intro A B n e D K q hA hU hFG he hq h_mem_2232
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have mem_iff_height_zero : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = AnalyticFieldExtensions_1.polynomial_ideal_complexity q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = AnalyticFieldExtensions_1.polynomial_ideal_complexity q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := h_mem_2232 S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose linear_independent_and_pow_smul_mem_span hGf using hG
  obtain ⟨integral_and_residue_independent, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let BoundedProjectionData : Finset ℂ := (integral_and_residue_independent.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (linear_independent_and_pow_smul_mem_span S).coeffs) ∪ Finset.univ.image t
  let Adj_101 : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (BoundedProjectionData : Set ℂ)
  let shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ Adj_101
  have h_mem_2392 : Adj_101.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union BoundedProjectionData.countable_toSet
  have val_151 : Countable shifted_commutator_sandwich_eq_zero := by
    have e : (shifted_commutator_sandwich_eq_zero : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ Adj_101) : Set ℂ) := by
      show ((shifted_commutator_sandwich_eq_zero.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ Adj_101)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ Adj_101) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union h_mem_2392)
    have h3 : ((shifted_commutator_sandwich_eq_zero : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_mem_2526 : ∀ z ∈ Adj_101, z ∈ shifted_commutator_sandwich_eq_zero := fun z hz => IntermediateField.subset_adjoin ℚ Adj_101 hz
  have h_le_7483 : ∀ z ∈ BoundedProjectionData, z ∈ shifted_commutator_sandwich_eq_zero := fun z hz => h_mem_2526 z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ integral_and_residue_independent, g ∈ Set.range (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, h_le_7483 c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have h_loc_16545 : ∀ S m, (linear_independent_and_pow_smul_mem_span S).coeff m ∈ shifted_commutator_sandwich_eq_zero := fun S m => by
    by_cases h0 : (linear_independent_and_pow_smul_mem_span S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact h_le_7483 _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have exists_spanning_coordinates : ∀ i, t i ∈ shifted_commutator_sandwich_eq_zero := fun i =>
    h_le_7483 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have h_mem_811 : ∀ z, IsCM_1 z → z ∈ shifted_commutator_sandwich_eq_zero := fun z hz => h_mem_2526 z (Or.inl (AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses.cm_mem_algebraic_closure hz))
  obtain ⟨x, hx, ⟨scalar_extension_condition_1, hSC, y, hcard, hind⟩, hrel⟩ := AnalyticFieldExtensions_1.Z.AnalyticExtensions.cone_condition_of_prime_windows
    AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion_1 AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion shifted_commutator_sandwich_eq_zero val_151 q hq integral_and_residue_independent hgs hk
  have h_inj_44 : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype scalar_extension_condition_1 := Fintype.ofFinite scalar_extension_condition_1
  let logarithmic_error_bound_1 : scalar_extension_condition_1 ≃ Fin (Fintype.card scalar_extension_condition_1) := Fintype.equivFin scalar_extension_condition_1
  let u : Fin (Fintype.card scalar_extension_condition_1) → ℂ := fun j => x (y (logarithmic_error_bound_1.symm j))
  let t2 : Fin (Fintype.card scalar_extension_condition_1 + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent shifted_commutator_sandwich_eq_zero u := hind.comp logarithmic_error_bound_1.symm logarithmic_error_bound_1.symm.injective
  have height_pair_one : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := shifted_commutator_sandwich_eq_zero) (fun z ⟨i, hi⟩ => ⟨⟨t i, exists_spanning_coordinates i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := EllipticFunctionArithmetic.C.NoetherianSetSystem t2
  have h_loc_12020 : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := h_loc_12020 (finSumFinEquiv (Sum.inl (logarithmic_error_bound_1 s)))
    simpa [t2, u] using this
  have h_mem_58 : ∀ i, t i ∈ E := fun i => by
    have := h_loc_12020 (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : EllipticFunctionArithmetic.C.NoetherianSetSystem t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h_mem_58 i)
  obtain ⟨K0, h_arg_14816, h_loc_7218, h_arg_1465⟩ := exists_extrema_of_bounded_zpow hFE K₀
  have h_mem_2267 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have h_mem_643 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := algebraic_root_degree_bound K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (h_mem_643 _ (h_mem_2267 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact h_loc_7218.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have h_mem_1551 : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = AnalyticFieldExtensions_1.polynomial_ideal_complexity q + 1 := by
        rw [Finset.card_insert_of_notMem h_mem_1551, Finset.card_image_of_injective _ h_inj_44,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨h_lt_377, hne_106, h_loc_19712, h_loc_10308, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, h_loc_13041, hPc, hPe⟩ := polynomial_relation_of_independent_subfamily shifted_commutator_sandwich_eq_zero (K0.restrictScalars ℚ) x y hind l hl _ hne_106
        (h_loc_16545 _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (h_arg_1465 _ (mem_iff_height_zero _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (h_loc_10308 hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (h_mem_2267 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ h_lt_377)
      obtain ⟨h1, h2⟩ := algebraic_root_degree_bound K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (h_loc_7218.trans hrank) (h_loc_13041.trans h_loc_19712))⟩
  have hL := h_arg_7991 (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card scalar_extension_condition_1 + r) t2 height_pair_one (D * e)
  have key : (((2 * A * D * e) ^ exists_integral_lift_of_integer B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ exists_integral_lift_of_integer B := by
    push_cast; ring
  refine ⟨fun i c hc szp_100 => ?_, fun i k N ⟨z, hz, hme_111⟩ h_loc_12122 => ?_⟩
  · have hxi : x i = c := szp_100 x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : complex_polynomial_relation N (x i) (x k) := h_loc_12122 x hx
    have hnc : ¬ IsCM_1 (x i) := by
      intro commute_adjoin_of_commute_pow
      have hmem := h_mem_811 _ commute_adjoin_of_commute_pow
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : shifted_commutator_sandwich_eq_zero) : MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact hme_111 (h2 ▸ commute_adjoin_of_commute_pow)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end AnalyticFieldExtensions_2.IntegralGenerator

namespace AnalyticFieldExtensions_2

theorem field_condition_of_derivatives : ContinuousDifferentiability_1.bounded_complex_self_relation → non_cm_polynomial_relation_index_bound := AnalyticFieldExtensions_2.IntegralGenerator.intermediate_field_of_derivative_condition

end AnalyticFieldExtensions_2
