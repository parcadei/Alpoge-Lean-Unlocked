module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.MemGenOfFixedByAut_M69488
public import P.AlgOfSizeOfMap_M84168
public import P.EvalTwoOptionEquivLeftEqAeval_M92764
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem three_mul_add_one_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem exceptional_algebra_map {g : ℕ} {σ F F' : Type} [CommRing F] [CommRing F'] (f : F →+* F') {t : σ → F}
    (h : Exceptional_1 g t) : Exceptional_1 g fun i => f (t i) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
  have h1 := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) t f.toIntAlgHom) H
  rw [AlgHom.comp_apply, hH, map_zero] at h1
  simpa using h1.symm

private theorem algebraic_size_under_embedding {g : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : Exceptional_1 g fun _ : Unit => x) : Alg_102 g y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h0 => h_ne_zero_173 ?_,
    (bombieri_lang_height_conjecture_holds_1 Unit (Option τ) g g H H).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    exact hH

private theorem is_algebraic_of_intermediate_field_subset {Ω : Type} [Field Ω] [Algebra ℚ Ω] {F F' : IntermediateField ℚ Ω} (h : F ≤ F')
    {x : Ω} (hx : IsAlgebraic F x) : IsAlgebraic F' x :=
  IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.toSubalgebra_le_toSubalgebra.2 h) hx

private theorem bounded_weighted_component_1 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (w : σ → ℕ) (k : ℕ) : Bounded_1 g (weightedHomogeneousComponent w k P) := by
  classical
  have hsub : (weightedHomogeneousComponent w k P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    rw [mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w k P).support, ((weightedHomogeneousComponent w k P).coeff a).natAbs
      ≤ ∑ a ∈ (weightedHomogeneousComponent w k P).support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [coeff_weightedHomogeneousComponent]; split_ifs <;> simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private def two_block_coordinate_weight (σ κ : Type) : σ ⊕ κ → ℕ := Sum.elim (fun _ => 1) fun _ => 0

private theorem sum_weighted_components {σ κ : Type} {D : ℕ} {P : MvPolynomial (σ ⊕ κ) ℤ}
    (hP : P.totalDegree ≤ D) :
    ∑ k ∈ Finset.range (D + 1), weightedHomogeneousComponent (two_block_coordinate_weight σ κ) k P = P := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_weightedHomogeneousComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · symm
    by_contra h0
    apply hd
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ (le_trans (le_totalDegree (mem_support_iff.2 h0)) hP)
    rw [Finsupp.weight_apply]
    refine Finsupp.sum_le_sum fun i _ => ?_
    cases i <;> simp [two_block_coordinate_weight]

private theorem exists_weighted_homogeneous_lift_1 {σ κ : Type} (o : σ) {g : ℕ} {P : MvPolynomial (σ ⊕ κ) ℤ} (hP : Bounded_1 g P) :
    ∃ Q : MvPolynomial (σ ⊕ κ) ℤ, Bounded_1 (3 * g + 1) Q ∧ IsWeightedHomogeneous (two_block_coordinate_weight σ κ) Q g ∧
      ∀ (R : Type) [CommRing R] (x : σ ⊕ κ → R), x (Sum.inl o) = 1 → aeval x Q = aeval x P := by
  classical
  have hL := bombieri_lang_height_conjecture_holds_1 (σ ⊕ κ) (σ ⊕ κ) g g P P
  refine ⟨∑ k ∈ Finset.range (g + 1), X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (two_block_coordinate_weight σ κ) k P,
    ?_, ?_, ?_⟩
  · have h_loc_5629 : ∀ k ∈ Finset.range (g + 1), Bounded_1 (2 * g)
        (X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (two_block_coordinate_weight σ κ) k P) := by
      intro k _
      have hX := (bombieri_lang_height_conjecture_holds_1 (σ ⊕ κ) (σ ⊕ κ) 1 1 (X (Sum.inl o)) (X (Sum.inl o))).2.2.2.2.2.2.2.1
        ((bombieri_lang_height_conjecture_holds_1 (σ ⊕ κ) (σ ⊕ κ) 1 1 0 0).2.2.1 (Sum.inl o)) (g - k)
      have hm := (bombieri_lang_height_conjecture_holds_1 (σ ⊕ κ) (σ ⊕ κ) ((g - k) * 1) g (X (Sum.inl o) ^ (g - k))
        (weightedHomogeneousComponent (two_block_coordinate_weight σ κ) k P)).2.2.2.2.2.2.1 hX
        (bounded_weighted_component_1 hP _ k)
      exact hm.mono (by omega)
    have hs := ((bombieri_lang_height_conjecture_holds_1 (σ ⊕ κ) ℕ (2 * g) (2 * g) P P).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.range (g + 1))
      (fun k => X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (two_block_coordinate_weight σ κ) k P)
      h_loc_5629).1
    rw [Finset.card_range] at hs
    exact hs.mono (by omega)
  · refine IsWeightedHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := ((isWeightedHomogeneous_X ℤ (two_block_coordinate_weight σ κ) (Sum.inl o)).pow (g - k)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := two_block_coordinate_weight σ κ) k P)
    convert h1 using 1
    simp [two_block_coordinate_weight]
    omega
  · intro R _ x hx
    have exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ g := hP.1
    conv_rhs => rw [← sum_weighted_components exists_weighted_homogeneous_monic_relation]
    simp [map_sum, hx]

private theorem homogeneous_specialize_constants {σ κ R : Type} [CommRing R] {n : ℕ}
    {φ : MvPolynomial (σ ⊕ κ) ℤ} (hφ : IsWeightedHomogeneous (two_block_coordinate_weight σ κ) φ n) (c : κ → R) :
    (aeval (Sum.elim X fun i => C (c i)) φ : MvPolynomial σ R).IsHomogeneous n := by
  classical
  rw [φ.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw : Finsupp.weight (two_block_coordinate_weight σ κ) d = n := hφ (mem_support_iff.1 hd)
  have height_bound_prod : IsHomogeneous
      (d.prod fun i k => (Sum.elim X (fun i => C (c i)) i : MvPolynomial σ R) ^ k) n := by
    rw [← hw, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    cases i with
    | inl j => simpa [two_block_coordinate_weight] using (isHomogeneous_X R j).pow (d (Sum.inl j))
    | inr j => simpa [two_block_coordinate_weight] using (isHomogeneous_C σ (c j)).pow (d (Sum.inr j))
  have hC : IsHomogeneous (algebraMap ℤ (MvPolynomial σ R) (φ.coeff d)) 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isHomogeneous_C σ _
  simpa using hC.mul height_bound_prod

theorem projective_point_specialization {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (torsion_points : galois_valuation_condition_1 G) (S : SmoothHomogeneousPresentation)
    {g m : ℕ} (hgm : g ≤ m) (hr : S.r + 1 ≤ g) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    {Z : S.G.FieldValuedPoint K₀} {h_loc_18639 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω]
    [IsScalarTower S.E K₀ Ω] {Ψ : S.G.FieldValuedPoint Ω} {o' : Fin (S.r + 1)}
    {y : Fin (S.r + 1) → Ω} (hy : S.ω.projective_chart_condition_1 o' y) (hΨ : Ψ.BaseChangeCompatibility y)
    (uniform_points_of_torsion_orbit_sum : ∀ l, Alg_102 m (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l))
    (hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → S.E) (d : ℕ) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ),
      Fintype.card κ ≤ G^[6] m ∧ (∀ i, Exceptional_1 (G^[6] m) fun _ : Unit => c i) ∧
      (∀ l, Bounded_1 (G^[6] m) (A l)) ∧
      (∀ l, (aeval (Sum.elim X fun i => C (c i)) (A l) : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous d) ∧
      Ψ.BaseChangeCompatibility fun l => aeval (Sum.elim (fun j => algebraMap K₀ Ω (ζ j)) fun i => algebraMap S.E Ω (c i)) (A l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hL := polynomial_presentation_property G hG
  have hle : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j h => hL.2.2.2.1 i j m m h le_rfl
  have hm1 : m ≤ G m := (hL.1 m).le
  have hr : S.r + 1 ≤ m := hr.trans hgm
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  set h_loc_19054 : T₀ → Ω := fun t => ξ t with h_mem_1314
  have h_loc_23709 : ξ h_loc_18639 = 1 := by simp [ξ, int_109.1.2.1]
  have hind : AlgebraicIndependent S.E h_loc_19054 :=
    int_109.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (algebraMap K₀ Ω).injective
  have h_loc_16367 : AlgebraicIndependent ℚ h_loc_19054 := (S.algebraic_independent_iff_rat h_loc_19054).1 hind
  have h_loc_24765 : ∀ l, Alg_102 g h_loc_19054 (ξ l) := fun l => by
    have e : (fun o : Option T₀ => o.elim (ξ l) h_loc_19054) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change Exceptional_1 g _
    rw [e]
    exact exceptional_algebra_map _ (int_109.2.2.2 l)
  have h_loc_10201 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range h_loc_19054)) (y l) := fun l =>
    normalized_valuation_condition_2.is_algebraic_adjoin_of_alg_of_size h_loc_16367 (uniform_points_of_torsion_orbit_sum l)
  have h_loc_14287 : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ l, σ (y l) = y l := by
    intro σ hσ l
    have h1 := S.G.base_change_compatibility_map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) hΨ
    rw [hfix σ hσ] at h1
    have h2 := valued_point_condition.eq_of_base_change_compatibility hΨ h1 hy.2.1 (by simp [hy.2.1])
    exact (congrFun h2 l).symm
  set h_mem_747 : S.E ⊕ Fin (S.r + 1) → Ω := Sum.elim (fun e => algebraMap S.E Ω e) ξ with h_le_923
  have h_le_8691 : IntermediateField.adjoin ℚ (Set.range h_loc_19054) ≤ gen h_mem_747 :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr t, rfl⟩)
  have h_loc_12020 : ∀ l, y l ∈ gen h_mem_747 := fun l =>
    valued_point_condition.mem_gen_of_fixed_by_aut (k := S.E) h_mem_747
      (fun c => IntermediateField.subset_adjoin _ _ ⟨Sum.inl c, rfl⟩) (y l)
      (is_algebraic_of_intermediate_field_subset h_le_8691 (h_loc_10201 l)) (fun σ hσ => h_loc_14287 σ (fun j => hσ (Sum.inr j)) l)
  have hcard : Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1)) + Fintype.card T₀ ≤ G m := by
    have hT : T₀.card ≤ S.r + 1 := by simpa using T₀.card_le_univ
    have := three_mul_add_one_le_window hG m
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hsize : ∀ l, Alg_102 (G m) h_loc_19054 (Sum.elim ξ y l) := by
    intro l
    cases l with
    | inl j => exact (h_loc_24765 j).mono (hgm.trans hm1)
    | inr j => exact (uniform_points_of_torsion_orbit_sum j).mono hm1
  obtain ⟨V, s, hV, -, hs, hspec⟩ :=
    torsion_points (G m) (Fin (S.r + 1) ⊕ Fin (S.r + 1)) T₀ S.E Ω h_loc_19054 (Sum.elim ξ y) hcard hind hsize
  have h_loc_2950 : ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ t ∈ V, σ (algebraMap S.E Ω t) = algebraMap S.E Ω t) → ∀ q ∈ s,
      ∀ x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω, aeval (fun i => σ (x i)) q = σ (aeval x q) := by
    intro σ hσ q hq x
    simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hσ _ ((hs q hq).2 d)]
  let φ : MvPolynomial (S.E ⊕ Fin (S.r + 1)) ℚ →ₐ[ℚ]
      MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    aeval (Sum.elim (fun e => C e) fun j => X (Sum.inl j))
  have hφ : ∀ (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω) (p : MvPolynomial (S.E ⊕ Fin (S.r + 1)) ℚ),
      aeval x (φ p) = aeval (Sum.elim (fun e => algebraMap S.E Ω e) fun j => x (Sum.inl j)) p := by
    intro x p
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ)
      (Sum.elim (fun e : S.E => (C e : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E))
        fun j => X (Sum.inl j))
      ((aeval x).restrictScalars ℚ)) p
    rw [AlgHom.comp_apply] at h
    refine h.trans (congrArg (fun F => aeval F p) (funext fun i => ?_))
    cases i <;> simp
  have h_loc_10831 : ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ t ∈ V, σ (algebraMap S.E Ω t) = algebraMap S.E Ω t) →
      (∀ j, σ (ξ j) = ξ j) → ∀ l, σ (y l) = y l := by
    intro σ h_le_1695 h_loc_19902 l
    have commuting_matrix_polynomial_relation : is_specialization_over S.E (Sum.elim ξ y) (fun i => σ (Sum.elim ξ y i)) :=
      (hspec Ω _).1 fun q hq => by rw [h_loc_2950 σ h_le_1695 q hq, (hspec Ω _).2 (fun _ h => h) q hq, map_zero]
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ h_mem_747 (y l)).1 (h_loc_12020 l)
    by_cases tan_101 : aeval h_mem_747 q = 0
    · rw [hpq, tan_101, div_zero, map_zero]
    have hrel : aeval (Sum.elim ξ y) (φ q * X (Sum.inr l) - φ p) = 0 := by
      rw [map_sub, map_mul, aeval_X, hφ, hφ]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← h_le_923]
      have h1 : aeval h_mem_747 q * (aeval h_mem_747 p / aeval h_mem_747 q) = aeval h_mem_747 p := by field_simp
      rw [← hpq] at h1
      rw [h1, sub_self]
    have h_loc_22248 := commuting_matrix_polynomial_relation _ hrel
    rw [map_sub, map_mul, aeval_X, hφ, hφ] at h_loc_22248
    simp only [Sum.elim_inl, Sum.elim_inr, h_loc_19902] at h_loc_22248
    rw [← h_le_923] at h_loc_22248
    have hy' : y l * aeval h_mem_747 q = aeval h_mem_747 p := by rw [hpq]; field_simp
    apply mul_right_cancel₀ tan_101
    linear_combination h_loc_22248 - hy'
  set w' : Fin (S.r + 1) ⊕ V → Ω := Sum.elim ξ fun t => algebraMap S.E Ω t with hw'
  have hle' : IntermediateField.adjoin ℚ (Set.range h_loc_19054) ≤ gen w' :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl t, rfl⟩)
  have hmem : ∀ l, y l ∈ gen w' := fun l =>
    valued_point_condition.mem_gen_of_fixed_by_aut (k := ℚ) w' (fun q => IntermediateField.algebraMap_mem _ q) (y l)
      (is_algebraic_of_intermediate_field_subset hle' (h_loc_10201 l))
      (fun σ hσ => h_loc_10831 σ (fun t ht => hσ (Sum.inr ⟨t, ht⟩)) (fun j => hσ (Sum.inl j)) l)
  let B : FinitelyIndexedField := { K := Ω, τ := T₀, y := h_loc_19054, indep := h_loc_16367 }
  have map_product_le_add_degree_1 : B.Inv_100 (G^[3] m) w' := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card T₀ ≤ _
      rw [Fintype.card_coe]
      have hT : T₀.card ≤ S.r + 1 := by simpa using T₀.card_le_univ
      exact (hT.trans hr).trans (hle 0 3 (by omega))
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      exact (hL.2.2.2.2.1 2 m _ _ (hr.trans (hle 0 2 (by omega))) hV.1).1
    · intro i
      cases i with
      | inl j => exact (h_loc_24765 j).mono ((hgm.trans (hle 0 3 (by omega))))
      | inr t =>
        exact Alg_102.mono (hle 2 3 (by omega))
          (algebraic_size_under_embedding (exceptional_algebra_map (algebraMap S.E Ω) (hV.2 t t.2)))
  choose a b ha hb analytic_polynomial_condition_of_special_linear hab using fun l =>
    hT.1.2.2.2.2.1 B (G^[3] m) (Fin (S.r + 1) ⊕ V) w' (y l) map_product_le_add_degree_1
      ((uniform_points_of_torsion_orbit_sum l).mono (hle 0 3 (by omega))) (hmem l)
  let A' : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ V) ℤ :=
    fun l => a l * ∏ j ∈ Finset.univ.erase l, b j
  have hu : ∏ j, aeval w' (b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => analytic_polynomial_condition_of_special_linear j
  have h_loc_6212 : Ψ.BaseChangeCompatibility fun l => aeval w' (A' l) := by
    have h1 := hΨ.smul hu
    convert h1 using 1
    funext l
    simp only [A', map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hab l]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval w' (b j)) (Finset.mem_univ l)]
    ring
  have h_loc_1505 : ∀ l, Bounded_1 (G^[5] m) (A' l) := by
    intro l
    have hp := ((bombieri_lang_height_conjecture_holds_1 (Fin (S.r + 1) ⊕ V) (Fin (S.r + 1)) (G^[4] m) (G^[4] m) (a l)
      (a l)).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.univ.erase l) b fun j _ => hb j).2
    have hm := (bombieri_lang_height_conjecture_holds_1 (Fin (S.r + 1) ⊕ V) (Fin (S.r + 1)) (G^[4] m) _ (a l)
      _).2.2.2.2.2.2.1 (ha l) hp
    refine hm.mono ?_
    have hc : (Finset.univ.erase l).card + 1 ≤ G^[4] m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
      exact (by omega : S.r + 1 ≤ m).trans (hle 0 4 (by omega))
    have := (hL.2.2.2.2.1 4 m _ _ hc le_rfl).2.1
    nlinarith
  choose Q hQb h_loc_6632 hQe using fun l => exists_weighted_homogeneous_lift_1 (κ := V) h_loc_18639 (h_loc_1505 l)
  refine ⟨V, inferInstance, fun t => t, G^[5] m, Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact hV.1.trans (hle 2 6 (by omega))
  · exact fun i => (hV.2 i i.2).mono (hle 2 6 (by omega))
  · intro l
    refine (hQb l).mono ?_
    have := three_mul_add_one_le_window hG (G^[5] m)
    rwa [← Function.iterate_succ_apply' G 5 m] at this
  · exact fun l => homogeneous_specialize_constants (h_loc_6632 l) _
  · convert h_loc_6212 using 2 with l
    exact hQe l Ω w' h_loc_23709

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
