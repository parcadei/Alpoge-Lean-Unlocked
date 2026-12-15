import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace ValuationLift

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev residue_field_algebra_2 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def exists_residue_specialization (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem specialization_eq_residue {a : K} (h : a ∈ O) : exists_residue_specialization O a = residue O ⟨a, h⟩ := by
  simp [exists_residue_specialization, h]

theorem residue_specialization_add {a c : K} (ha : a ∈ O) (hc : c ∈ O) : exists_residue_specialization O (a + c) = exists_residue_specialization O a + exists_residue_specialization O c := by
  rw [specialization_eq_residue ha, specialization_eq_residue hc, specialization_eq_residue (add_mem ha hc), ← map_add]; rfl

theorem residue_specialization_mul {a c : K} (ha : a ∈ O) (hc : c ∈ O) : exists_residue_specialization O (a * c) = exists_residue_specialization O a * exists_residue_specialization O c := by
  rw [specialization_eq_residue ha, specialization_eq_residue hc, specialization_eq_residue (mul_mem ha hc), ← map_mul]; rfl

theorem specialization_eq_one_iff : exists_residue_specialization O 1 = 1 := by
  rw [specialization_eq_residue O.one_mem, ← map_one (residue O)]; rfl

theorem residue_specialization_ne_zero {a : K} (ha : a ∈ O) : exists_residue_specialization O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [specialization_eq_residue ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem residue_change_of_variable_1 {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : exists_residue_specialization O a⁻¹ = (exists_residue_specialization O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : exists_residue_specialization O 0 = 0 := by rw [specialization_eq_residue O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : exists_residue_specialization O a * exists_residue_specialization O a⁻¹ = 1 := by rw [← residue_specialization_mul ha ha', mul_inv_cancel₀ h0, specialization_eq_one_iff]
  exact eq_inv_of_mul_eq_one_right h1

theorem mem_and_inv_mem_of_valuation_one_1 {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem aeval_mem_and_residue_1 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = exists_residue_specialization O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ exists_residue_specialization O (aeval z P) = aeval (fun i => exists_residue_specialization O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [residue_specialization_add hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [residue_specialization_mul hP.1 (hz i), hP.2]⟩

theorem independent_of_residue_independent (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = exists_residue_specialization O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => exists_residue_specialization O (z i)) : SeparatedBasisData L O z := by
  intro P hP
  have hr := aeval_mem_and_residue_1 hL halg z hz P
  rw [← residue_specialization_ne_zero hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem residue_independent_of_separated_basis (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = exists_residue_specialization O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : SeparatedBasisData L O z) :
    AlgebraicIndependent L fun i => exists_residue_specialization O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := aeval_mem_and_residue_1 hL halg z hz P
  exact (residue_specialization_ne_zero hr.1).2 (h P hP) (hr.2.trans h0)


theorem residue_specialization_at_chart_prime (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = exists_residue_specialization O (algebraMap L K a))
    (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b))
    (hO : (O : Set K) = X.localRing_1 b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (intermediate_field_matrix_2 : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (h_loc_16694 : ∀ i, exists_residue_specialization O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : exists_residue_specialization O w ∈ C := by
  have h_loc_84 : ∀ a ∈ X.exists_chart_for_parameter_fiber b, a ∈ O ∧ exists_residue_specialization O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ exists_residue_specialization O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [residue_specialization_mul (hx i).1 (hx b).2, residue_change_of_variable_1 (hx b).1 (hx b).2]
      exact C.mul_mem (h_loc_16694 i) (C.inv_mem (h_loc_16694 b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact intermediate_field_matrix_2 a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [residue_specialization_add ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [residue_specialization_mul ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.localRing_1 b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, hlo_119⟩ := hw'
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem_prime_2 hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact inv_mem_local_ring hs
  have h1 := h_loc_84 _ s.2
  have h2 := h_loc_84 _ hlo_119
  have h_loc_7563 : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [h_loc_7563, residue_specialization_mul h2.1 hsi, residue_change_of_variable_1 h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem residue_algebraic_of_unit_leading_coeff (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ exists_residue_specialization O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (exists_residue_specialization O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨h_ne_99, h_loc_11310⟩ := hl
  replace h_loc_11310 : h_ne_99.map O.subtype = P := h_loc_11310
  have hcoeff : ∀ d, residue O (h_ne_99.coeff d) = exists_residue_specialization O (P.coeff d) := by
    intro d
    have h : (h_ne_99.coeff d : K) = P.coeff d := by rw [← h_loc_11310, Polynomial.coeff_map]; rfl
    rw [specialization_eq_residue (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : h_ne_99.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(h_ne_99.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = h_ne_99.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (h_ne_99.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (residue_specialization_ne_zero (hPc _).1).2 hlead h0
  · have exi_115 : h_ne_99.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := h_ne_99) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, h_loc_11310] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, specialization_eq_residue hx,
      Polynomial.eval₂_at_apply, exi_115, map_zero]

theorem prime_specialization_of_uniformizer : valuation_bound_of_integral_submodule := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have backward_orbit_weight_2 : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, h_arg_14636, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) backward_orbit_weight_2.to_subtype_range
  have h_le_952 : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 h_le_952
    have : Finite B := Finite.of_equiv _ eB.symm
    have h_finite_41 : B.Finite := Set.toFinite B
    have h_le_2768 : h_finite_41.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B h_finite_41, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ h_finite_41.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact h_finite_41.mem_toFinset.2 (h_arg_14636 ⟨j, rfl⟩)
    have h_loc_2541 : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ backward_orbit_weight_2.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨h_finite_41.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact h_finite_41.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨h_finite_41.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [h_le_2768, h_loc_2541] at hle
      rw [Finset.card_sdiff_of_subset hsub, h_le_2768, h_loc_2541]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.integral_comparison_eq, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set finite_family_space : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with h_arg_11018
  have automorphic_norm_condition_holds : ∀ c ∈ B, c ∈ IntermediateField.adjoin L finite_family_space := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L finite_family_space (Or.inr hc')
  have h_loc_17598 : ∀ a : K, IsAlgebraic (Algebra.adjoin L finite_family_space) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L finite_family_space).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact automorphic_norm_condition_holds c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L finite_family_space) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := h_loc_17598 (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L finite_family_space) K),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hP0, fun d => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (P.coeff d).2
    · rw [Polynomial.eval_map_algebraMap]; exact hP
  choose P hP0 hPc hPx using hrel
  refine ⟨Finset.univ.image X.x ∪ Finset.univ.image (fun j => (Y.x j : K)) ∪ s ∪
    Finset.univ.image (fun i => (P i).leadingCoeff), ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨⟨⟨fun ⟨i, hi⟩ => X.x_ne i hi, fun ⟨j, hj⟩ => Y.x_ne j (by exact_mod_cast hj)⟩,
      fun h0 => hB.1.ne_zero ⟨0, hsB h0⟩ rfl⟩,
      fun ⟨i, hi⟩ => hP0 i (Polynomial.leadingCoeff_eq_zero.1 hi)⟩
  intro O h_loc_22298 hT
  obtain ⟨hL, -, z, h_mem_1253, h_arg_2895⟩ := hDiv L K X n O ⟨u, hu⟩ hX h_loc_22298
  obtain ⟨-, b, q, hO⟩ := h_loc_22298
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => mem_and_inv_mem_of_valuation_one_1 (hT _ (by simp))
  have h_mem_1021 : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have finite_family_of_valuation_bound : ∀ c ∈ s, c ∈ O := fun c hc => (mem_and_inv_mem_of_valuation_one_1 (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨h_mem_1021, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := residue_field_algebra_2 O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = exists_residue_specialization O (algebraMap L K a) :=
    fun a => (specialization_eq_residue (hL a)).symm
  have hGK : ∀ c ∈ finite_family_space, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (mem_and_inv_mem_of_valuation_one_1 (h_mem_1021 j)).1
    · exact finite_family_of_valuation_bound c hc
  set G : Set (IsLocalRing.ResidueField O) := exists_residue_specialization O '' finite_family_space with h_arg_8043
  set A' := Algebra.adjoin L G with h_arg_7001
  have hlo_118 : ∀ a ∈ Algebra.adjoin L finite_family_space, a ∈ O ∧ exists_residue_specialization O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [residue_specialization_add ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [residue_specialization_mul ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with h_arg_4861
  have h_loc_10218 : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have h_loc_16694 : ∀ i, exists_residue_specialization O (X.x i) ∈ C := fun i => (h_loc_10218 _).2
    (residue_algebraic_of_unit_leading_coeff A' (hxu i).1 (P i) (fun d => hlo_118 _ (hPc i d)) (hPx i) (hcu i))
  have intermediate_field_matrix_2 : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (h_loc_10218 _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have szp_100 : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := residue_specialization_at_chart_prime hL halg X b q hO hxu C.toSubfield intermediate_field_matrix_2 h_loc_16694 w.2
    rw [specialization_eq_residue w.2] at h
    exact (h_loc_10218 _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨szp_100⟩
  obtain ⟨matrix_reindex_condition, h_arg_12556, h_le_3745⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have h_ne_140 : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have h_finite_38 : matrix_reindex_condition.Finite := h_ne_140.subset h_arg_12556
  have hz' := residue_independent_of_separated_basis hL halg z h_mem_1253 h_arg_2895
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk matrix_reindex_condition := by
    rw [h_le_3745.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ matrix_reindex_condition.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_finite_38] at h1; exact_mod_cast h1
  set extend_with_witnesses := exists_residue_specialization O '' Set.range (fun j => (Y.x j : K)) with h_arg_2211
  have h3 : matrix_reindex_condition.ncard ≤ (matrix_reindex_condition ∩ extend_with_witnesses).ncard + s.card := by
    have hsub : matrix_reindex_condition ⊆ (matrix_reindex_condition ∩ extend_with_witnesses) ∪ exists_residue_specialization O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := h_arg_12556 hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := exists_residue_specialization O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc matrix_reindex_condition.ncard ≤ ((matrix_reindex_condition ∩ extend_with_witnesses) ∪ exists_residue_specialization O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((h_finite_38.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (matrix_reindex_condition ∩ extend_with_witnesses).ncard + (exists_residue_specialization O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (matrix_reindex_condition ∩ extend_with_witnesses).ncard + s.card := by omega
  have h4 : p - 1 ≤ (matrix_reindex_condition ∩ extend_with_witnesses).ncard := by omega
  have h_finite_48 : (matrix_reindex_condition ∩ extend_with_witnesses).Finite := h_finite_38.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(matrix_reindex_condition ∩ extend_with_witnesses) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_finite_48]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, exists_residue_specialization O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, independent_of_residue_independent hL halg _ (fun i => (mem_and_inv_mem_of_valuation_one_1 (h_mem_1021 (σ i))).1) ?_⟩
  have hind := h_le_3745.1.comp (fun i => (⟨e i, (e i).2.1⟩ : matrix_reindex_condition))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end ValuationLift

theorem number_field_intermediate_valuation_property : valuation_bound_of_integral_submodule := by
  exact ValuationLift.prime_specialization_of_uniformizer

end w_arith.ValuedFieldExtensions_1
