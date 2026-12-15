module
public import P.AevalSpecialise_M89780
public import P.MapRationalMulVec_M00459
public import P.AevalOptionEqEval_M42115
public import P.AlgOfSizeMono_M59497
public import P.AutPowFactorialFixesRoot_M53379
public import P.ExistsHomogeneousSubstitution_M42211
public import P.OneMatrixAction_M60378
public import P.ConjApply_M41768
public import P.IterateEquivEqHomPow_M79528
public import P.AlgebraicIndependentIffRat_M57073
public import P.ExistsSpanningMatrixDecomposition_M03844
public import P.AddTwoLeMajorant_M25722
public import P.AevalSmulOfIsHomogeneous_M01468

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1


private theorem alg_of_size_mono_1 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  exact ⟨H, h_ne_zero_173, h_loc_24104.mono h, h_loc_17913⟩

private theorem map_aeval_int {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem eval_map_rename {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem pow_apply_eq_of_fixed_1 {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [finite_place_condition_3.ring_equiv_pow_apply]
  exact Function.iterate_fixed h c

private theorem specialization_of_alg_hom {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : is_specialization_over E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← intermediate_field_condition_108.aeval_alg_hom_apply, ZeroMemClass.coe_zero]
    exact hp
  rw [intermediate_field_condition_108.aeval_alg_hom_apply φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem exists_elimination_subinterval {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, over_object, -⟩ := normalized_valuation_condition_2.exists_spanning_matrix_decomposition (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have h_inj_21 : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 h_inj_21.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [h_inj_21.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := over_object x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem tower_family_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_loc_3734 : factorial_iterate_preserves_submodule G) (S : SmoothHomogeneousPresentation)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (SiegelGeometryCoreHypotheses : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, Alg_102 m (fun t : T' => W t) (W i))
    (hspec : is_specialization_over S.E W SiegelGeometryCoreHypotheses)
    (h_loc_3318 : ∀ h : MvPolynomial ι ℤ, Bounded_1 (G^[50] m) h → aeval W h ≠ 0 → aeval SiegelGeometryCoreHypotheses h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, SiegelGeometryCoreHypotheses (b j) = σ (SiegelGeometryCoreHypotheses (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (h_loc_7525 : Fin q → N) (h_mem_1664 : ∀ t, e t ∈ V)
    (h_loc_19121 : ∀ t t', e t (h_loc_7525 t') = if t = t' then 1 else 0) (hlo_136 : ∀ v ∈ V, v = ∑ t, v (h_loc_7525 t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, Bounded_1 (G^[20] m) A ∧ Bounded_1 (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (h_arg_5937 : Fin (S.r + 1) → ι) (h_arg_11248 : S.G.FieldValuedPoint Ω₁) (h_le_8707 : h_arg_11248.BaseChangeCompatibility fun l => W (h_arg_5937 l)) {o : Fin (S.r + 1)}
    (h_loc_230 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.FieldValuedPoint Ω₁) (h_monic_37 : Q₀.BaseChangeCompatibility h_loc_230) (h_arg_6743 : S.ω.projective_chart_condition_1 o h_loc_230)
    (H : AddSubgroup (S.G.FieldValuedPoint S.E)) (h_loc_21458 : S.binary_witt_polynomials (h_arg_11248 - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (h_linIndep_14 : AlgebraicIndependent ℚ fun t : T₀ => W (h_arg_5937 t)) {g : ℕ} (hgm : g ≤ m)
    (h_arg_4155 : ∀ l, Alg_102 g (fun t : T₀ => W (h_arg_5937 t)) (h_loc_230 l))
    (h_loc_8844 : ∀ l, IsAlgebraic (gen fun inu_100 : Fin q × N => e inu_100.1 inu_100.2) (h_loc_230 l)) (x : S.G.FieldValuedPoint S.E)
    (hx : x.BaseChangeCompatibility fun l => SiegelGeometryCoreHypotheses (h_arg_5937 l)) :
    ∃ (rational_box_approximation_of_common_zeros : S.G.FieldValuedPoint S.E) (M : ℕ), x - rational_box_approximation_of_common_zeros ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.arithmeticAction_1 σ ^ M) rational_box_approximation_of_common_zeros = rational_box_approximation_of_common_zeros := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have h_loc_22492 : Pol_100.is_adapted_family G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let h_loc_8448 := A
  choose A B h_loc_23078 h_loc_7283 hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun inu_100 => e inu_100.1 inu_100.2
  have h_loc_19851 : ∀ inu_100, Alg_102 (G^[21] m) y (Z inu_100) := by
    intro inu_100
    have h := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size h_loc_22492 hind (W ∘ a) (fun j => alg_of_size_mono_1 (hG.le_iterate_of_growth 20 m) (hsize (a j)))
      (h_loc_23078 inu_100.1 inu_100.2) (h_loc_7283 inu_100.1 inu_100.2) (hB0 inu_100.1 inu_100.2)
    have he : Z inu_100 = aeval (W ∘ a) (A inu_100.1 inu_100.2) / aeval (W ∘ a) (B inu_100.1 inu_100.2) :=
      eq_div_of_mul_eq (hB0 inu_100.1 inu_100.2) (by rw [mul_comm]; exact hAB inu_100.1 inu_100.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have h_le_5210 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have h_le_622 : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have h_loc_5822 : ∀ l, Alg_102 (G^[21] m) y (h_loc_230 l) := by
    intro l
    have h := independent_family_span_bound hG hT y hind (fun t : T₀ => W (h_arg_5937 t)) h_linIndep_14 (m := 2 * m) (by omega)
      (fun t => alg_of_size_mono_1 (by omega) (hsize (h_arg_5937 t))) (h_loc_230 l) (h_arg_4155 l)
    refine alg_of_size_mono_1 ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.lev_100 (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.iterate_le_iterate_add_1 4 h2).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  obtain ⟨t, htcard, over_object⟩ := exists_elimination_subinterval y Z fun inu_100 =>
    growth_duality_valuation_comparison.is_algebraic_adjoin_of_alg_of_size (E := ℚ) hind (h_loc_19851 inu_100)
  have h_loc_3537 : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.weight_lt_of_boundary_bound m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.lev_100 h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 h_loc_23105 hRb h_mem_2478 h_arg_6345 using fun l => interpolation_of_card_bound hT (κ := t) y hind (G^[21] m) h_loc_3537
    (fun s : t => Z s) (fun s => h_loc_19851 s) (h_loc_230 l) (h_loc_5822 l) (over_object (h_loc_230 l) (h_loc_8844 l))
  have h_le_6741 : ∀ p : MvPolynomial κ ℤ, aeval (SiegelGeometryCoreHypotheses ∘ b) p = σ (aeval (SiegelGeometryCoreHypotheses ∘ a) p) := fun p => by
    rw [map_aeval_int σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [map_aeval_int s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have h_le_6021 : ∀ t i, aeval (SiegelGeometryCoreHypotheses ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact h_loc_3318 _ (((h_loc_7283 t i).rename a).mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun inu_100 => rename a (A inu_100.1 inu_100.2)) fun inu_100 => rename b (A inu_100.1 inu_100.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun inu_100 => rename a (B inu_100.1 inu_100.2)) fun inu_100 => rename b (B inu_100.1 inu_100.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun inu_100 => s (Z inu_100)
  have hb : ∀ j, aeval SiegelGeometryCoreHypotheses (b' j) ≠ 0 := by
    rintro (inu_100 | inu_100)
    · change aeval SiegelGeometryCoreHypotheses (rename a _) ≠ 0
      rw [aeval_rename]
      exact h_le_6021 _ _
    · change aeval SiegelGeometryCoreHypotheses (rename b _) ≠ 0
      rw [aeval_rename, h_le_6741]
      exact (map_ne_zero σ).2 (h_le_6021 _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (inu_100 | inu_100)
    · change aeval W (rename a _) * e inu_100.1 inu_100.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e inu_100.1 inu_100.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have h_loc_2639 : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have h_loc_20452 : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have h_le_6587 : G^[20] m ≤ G^[22] m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (h_le_5210.trans (hG.le_iterate_of_growth 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [h_loc_20452]
      exact hG.lev_100 h_le_6587 le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.lev_100 h1 hc
    exact (hG.apply_le_iterate_succ h2).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have hlo_154 : ∀ l, aeval (fun s : t => aeval SiegelGeometryCoreHypotheses (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval SiegelGeometryCoreHypotheses (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    growth_duality_local_valuation_bound.aeval_ne_zero_of_bounded_ratio_specialization hG hMb W SiegelGeometryCoreHypotheses h_loc_3318 _ _
      (fun s => ⟨(h_loc_23078 _ _).rename a, (h_loc_7283 _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (h_arg_6345 l)
  have hlead : ∀ l, aeval (fun j => aeval SiegelGeometryCoreHypotheses (a' j) / aeval SiegelGeometryCoreHypotheses (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [h_loc_2639, aeval_rename]
    exact hlo_154 l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (h_loc_230 l) = 0 := fun l => by
    rw [eval_map_rename]
    exact h_mem_2478 l
  obtain ⟨A', φ, h_le_6360, h_lt_62, h_loc_9023, h_loc_13066, hφw, h_mem_219⟩ :=
    growth_duality_local_valuation_bound.exists_padic_polynomial_transform (E := S.E) W SiegelGeometryCoreHypotheses hspec a' b' w hb hw h_loc_230 R' hR' hlead
  have h_loc_22525 : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, h_loc_6635⟩ := finite_place_condition_3.exists_pos_iterate_eq_of_algebraic σ z
    exact ⟨j, hj, by rw [finite_place_condition_3.ring_equiv_pow_apply]; exact h_loc_6635⟩
  have com_102 : ∀ inu_100, φ ⟨Z inu_100, h_lt_62 (Sum.inl inu_100)⟩ =
      aeval (SiegelGeometryCoreHypotheses ∘ a) (A inu_100.1 inu_100.2) / aeval (SiegelGeometryCoreHypotheses ∘ a) (B inu_100.1 inu_100.2) := fun inu_100 => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl inu_100)
  have h_loc_5189 : ∀ inu_100, φ ⟨s (Z inu_100), h_lt_62 (Sum.inr inu_100)⟩ = σ (φ ⟨Z inu_100, h_lt_62 (Sum.inl inu_100)⟩) := fun inu_100 => by
    rw [com_102, map_div₀, ← h_le_6741, ← h_le_6741, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr inu_100)
  have hfix : ∀ inu_100, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z inu_100, h_lt_62 (Sum.inl inu_100)⟩) =
      φ ⟨Z inu_100, h_lt_62 (Sum.inl inu_100)⟩ := fun inu_100 => by
    exact periodic_automorphism_descent h_loc_3734 σ.toRingEquiv h_loc_22525 s h_loc_8448 hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e h_loc_7525
      h_mem_1664 h_loc_19121 hlo_136 (fun t i => h_lt_62 (Sum.inl (t, i))) (fun t i => h_lt_62 (Sum.inr (t, i))) (fun t i => h_loc_5189 (t, i))
      inu_100.1 inu_100.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, h_lt_62 (Sum.inl s)⟩
  have h_loc_18339 : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨h_loc_230 l, h_loc_9023 l⟩) = φ ⟨h_loc_230 l, h_loc_9023 l⟩ := by
    intro l
    set CanonicalAnticommutationRelations := (R l).map (aeval c).toRingHom with h_loc_10868
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval SiegelGeometryCoreHypotheses (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval SiegelGeometryCoreHypotheses (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact hlo_154 l
    have h_ne_zero_803 : CanonicalAnticommutationRelations ≠ 0 := fun h => hlc (by
      have h' : CanonicalAnticommutationRelations.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have scaled_root_bound : CanonicalAnticommutationRelations.IsRoot (φ ⟨h_loc_230 l, h_loc_9023 l⟩) := by
      have h := h_mem_219 l
      rw [eval_map_rename] at h
      rw [Polynomial.IsRoot, h_loc_10868, Polynomial.eval_map]
      exact h
    have h_loc_16179 : ∀ k, (σ.toRingEquiv ^ J) (CanonicalAnticommutationRelations.coeff k) = CanonicalAnticommutationRelations.coeff k := fun k => by
      rw [h_loc_10868, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [map_aeval_int]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := aut_pow_factorial_fixes_root (σ.toRingEquiv ^ J) CanonicalAnticommutationRelations h_ne_zero_803 h_loc_16179 scaled_root_bound
    have hd : CanonicalAnticommutationRelations.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((h_loc_23105 l).trans ?_)
      exact (hG.apply_le_iterate_succ (le_refl (G^[21] m))).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact pow_apply_eq_of_fixed_1 _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨h_loc_230 l, h_loc_9023 l⟩
  have hξ : S.ω.projective_chart_condition_1 o ξ := chart_condition_of_specialization S h_arg_6743 (specialization_of_alg_hom A' φ h_loc_230 h_loc_9023)
  obtain ⟨rational_box_approximation_of_common_zeros, h_arg_6226⟩ : ∃ P : S.G.FieldValuedPoint S.E, P.BaseChangeCompatibility ξ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.arithmeticAction_1 σ ^ (J * F)) rational_box_approximation_of_common_zeros = rational_box_approximation_of_common_zeros := by
    rw [tensor_action_pow]
    have h := base_change_arithmetic_action S (σ ^ (J * F)) h_arg_6226
    have h_loc_19754 : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := h_loc_18339 l
      rw [finite_place_condition_3.ring_equiv_pow_apply] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [h_loc_19754] at h
    exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext h h_arg_6226
  obtain ⟨PrimeToLevelData, h_le_5412, -⟩ := SmoothHomogeneousPresentation.exists_joint_measure_of_steps S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (h_arg_11248, x) ∈ PrimeToLevelData := by
    refine (h_le_5412 _ _).2 ⟨fun l => ⟨W (h_arg_5937 l), h_le_6360 (h_arg_5937 l)⟩, h_le_8707, ?_⟩
    have hXs : (fun l => φ ⟨W (h_arg_5937 l), h_le_6360 (h_arg_5937 l)⟩) = fun l => SiegelGeometryCoreHypotheses (h_arg_5937 l) := funext fun l => h_loc_13066 _
    rw [hXs]
    exact hx
  have h2 : (Q₀, rational_box_approximation_of_common_zeros) ∈ PrimeToLevelData := (h_le_5412 _ _).2 ⟨fun l => ⟨h_loc_230 l, h_loc_9023 l⟩, h_monic_37, h_arg_6226⟩
  have h3 : (h_arg_11248 - Q₀, x - rational_box_approximation_of_common_zeros) ∈ PrimeToLevelData := PrimeToLevelData.sub_mem h1 h2
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (h_le_5412 _ _).1 h3
  have commuting_matrix_polynomial_relation := HomogeneousCoefficientSystem.FieldValuedPoint.point_specialization_of_base_change (E := S.E) A'.val Subtype.val_injective φ z coordinate_height_bound_one hz2
  have hmem : x - rational_box_approximation_of_common_zeros ∈ H := by
    rw [← SetLike.mem_coe, ← h_loc_21458]
    exact commuting_matrix_polynomial_relation
  exact ⟨rational_box_approximation_of_common_zeros, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
