module
public import P.ExistsIndependentSubfamilySpanEq_M24853
public import P.Value_M42907
public import P.SpecializationAtMarkedPoint_M83650
public import P.IsAlgebraicAdjoinOfAlgOfSize_M35990
public import P.SumFinitePosLogLeHeight_M11215
public import P.PlaceValZero_M65899
public import P.AlgOfSizeMono_M13364
public import P.AlmostAllPlacesEqOne_M80869
public import P.ResidueCongrMul_M79188
public import P.FinitePlaceEvalBound_M00097
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift
open NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

private theorem map_aeval_int {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem alg_108 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : Alg_102 e w x) : Alg_102 e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← map_aeval_int, he, map_zero]

private theorem zero_alg_of_size {τ R : Type} [CommRing R] (v : τ → R) : Alg_102 1 v 0 :=
  ⟨X none, X_ne_zero _, (bombieri_lang_height_conjecture_holds_1 (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem alg_of_size_normalized_eval {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : Bounded_1 e H) : Alg_102 (e + 1) v (aeval v H) := by
  have hX : Bounded_1 e (X none : MvPolynomial (Option τ) ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 (Option τ) τ 1 e (X none) 0).1 he ((bombieri_lang_height_conjecture_holds_1 (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : Bounded_1 e (-(rename some H)) :=
    (bombieri_lang_height_conjecture_holds_1 (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((bombieri_lang_height_conjecture_holds_1 τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (bombieri_lang_height_conjecture_holds_1 (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem quot_of_size_mono {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : Quo_100 e w x) : Quo_100 e' w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  exact ⟨a, b, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ a a).1 h ha, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ b b).1 h hb, analytic_polynomial_condition_of_special_linear, hab⟩

private theorem aeval_mem_and_residue {K F σ : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      number_field_extension_of_intermediate.val_eq_hom_of_mem z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [number_field_extension_of_intermediate.has_value_at_add z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [number_field_extension_of_intermediate.residue_congr_mul z hp.1 (hx i), hp.2]⟩

private def restrict_field_valued_point_1 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : FieldValuedPoint K F) : FieldValuedPoint L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem restrict_field_point_apply {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : FieldValuedPoint K F) (x : L) :
    (restrict_field_valued_point_1 φ z).val x = z.val (φ x) := by
  unfold FieldValuedPoint.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (restrict_field_valued_point_1 φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (restrict_field_valued_point_1 φ z).A from h), dif_neg h]

private theorem number_field_log_product_formula_1 {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have wed_100 : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have h_mem_61 : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have h_loc_5342 : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have height_bound_prod := NumberField.prod_abs_eq_one hq
  rw [h_mem_61] at height_bound_prod
  have h := congrArg Real.log height_bound_prod
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (wed_100 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [h_loc_5342]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (wed_100 v) _).ne'

theorem homogeneous_system_growth_bound {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hT : GrowthDualityHypotheses G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.homogeneous_chart_data g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, Alg_102 (G^[20] g) (combine_selected_coordinates c U ξ T) (y f m)) (h_exists_166 : ∀ f, eva_106 Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (hz : point_preserves_bounded_nonvanishing (G' g) (combine_selected_coordinates c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    adelic_height (fun f => z.val (eva_106 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := number_field_extension_of_intermediate.rational_scalar_tower (k := k) (K := K)
  have hG : Num_100 G := blo_104.1
  have local_basis_condition := polynomial_presentation_property G hG
  have h_le_8207 : ∀ b, G^[99] b ≤ G' b := ((local_basis_condition.2.2.2.2.2.2.2.2.2.2 0 G' blo_104).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := local_basis_condition.2.2.2.1
  have exists_square_parameter_configuration : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(local_basis_condition.2.2.2.2.1 i b x y hx hy).1, (local_basis_condition.2.2.2.2.1 i b x y hx hy).2.1⟩
  have homogeneous_component_eq_self_1 : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have h_loc_15676 : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (local_basis_condition.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (h_le_8207 b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : Pol_100.EquivariantRadialContraction G := hT.1
  have hind : AlgebraicIndependent ℚ (combine_selected_coordinates c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := Fra_100.chart_dimension_eq_card hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_loc_8922 : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply h_exists_166 f
    unfold eva_106
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have h_loc_11622 : ∀ j, Alg_102 g (combine_selected_coordinates c U ξ T) (algebraMap k K (c j)) := valuation_tuple_compatibility.alg_of_size_of_bounded_root hΦ
  have h_loc_6914 : ∀ i l, Alg_102 g (combine_selected_coordinates c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have log_height_le_of_size_bound : ∀ i, Alg_102 (G^[27] g) (combine_selected_coordinates c U ξ T) (Fra_100.specialization_at_marked_point c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact valuation_tuple_compatibility.alg_111 (homogeneous_component_eq_self_1 27 g) (h_loc_11622 j)
    · exact valuation_tuple_compatibility.alg_111 (homogeneous_component_eq_self_1 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact valuation_tuple_compatibility.alg_111 (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (Fra_100.sta_100 γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (exists_square_parameter_configuration 20 g _ _ hY ((hng.trans (homogeneous_component_eq_self_1 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (exists_square_parameter_configuration 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (homogeneous_component_eq_self_1 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (h_loc_15676 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (exists_square_parameter_configuration 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (Fra_100.sta_100 γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [Fra_100.sta_100]
    omega
  obtain ⟨P, fin_110, emb, e, u, σ, h_loc_6245, h_loc_24806, h_loc_16134, h_loc_20356, h_le_2133, hquot, hframe, h_loc_2086⟩ :=
    Fra_100.geodesic_functional_estimate hL hG hn hind y hy0 hm log_height_le_of_size_bound
  set g₀ := G (G^[27] g) with hg₀
  have h_loc_382 : g₀ = G^[28] g := hsucc 27 g
  have h_le_6799 : G g₀ = G^[29] g := by rw [h_loc_382, hsucc]
  have h_le_5736 : 1 ≤ g₀ := h_loc_382 ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (h_loc_15676 28 g (by omega))
  have continuous_matrix_eq : G g₀ + 1 ≤ G^[30] g := h_le_6799 ▸ (exists_square_parameter_configuration 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (h_loc_15676 29 g (by omega)))).1
  have h_loc_20176 : ∀ x, Alg_102 (G^[30] g) (combine_selected_coordinates c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (valuation_tuple_compatibility.alg_111 (hG' 30 (by omega) g) hx)
  have h_lt_65 : ∀ a, combine_selected_coordinates c U ξ T a ∈ z.A := by
    intro a
    have h := alg_of_size_normalized_eval (combine_selected_coordinates c U ξ T) le_rfl ((bombieri_lang_height_conjecture_holds_1 (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (h_loc_20176 _ (valuation_tuple_compatibility.alg_111 ((by norm_num : 2 ≤ 10 ^ 9).trans (h_loc_15676 30 g (by omega))) h)).1
  have h_le_4529 : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans h_loc_382.ge)
  have h_mem_105 : ∀ f s, Quo_100 g₀ P.x (u f s) := fun f s => quot_of_size_mono h_le_5736 (hquot f s)
  have h_le_8402 : ∀ f, P.der_117 (u f) ≠ 0 := fun f h0 => h_exists_166 f (by rw [h_loc_2086 f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, h_arg_14408, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P fin_110 Y u h_loc_24806 h_loc_16134 h_le_4529 h_mem_105 h_le_8402
  have h_loc_15598 : ∀ x, (restrict_field_valued_point_1 emb z).val x = z.val (emb x) := restrict_field_point_apply emb z
  have hme_101 : ∀ f ∈ 𝒢, f ∈ (restrict_field_valued_point_1 emb z).A := by
    intro f hf
    have h1 := alg_108 emb (h_arg_14408.2 f hf)
    have h2 : emb ∘ (P.x ∘ fin_110) = combine_selected_coordinates c U ξ T ∘ e := funext h_loc_20356
    rw [h2] at h1
    have h3 := Fra_100.alg_of_size_comp_equiv e.symm h1
    have h4 : (combine_selected_coordinates c U ξ T ∘ e) ∘ e.symm = combine_selected_coordinates c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (h_loc_20176 _ (valuation_tuple_compatibility.alg_111 (h_le_6799 ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (restrict_field_valued_point_1 emb z) hme_101 with hex | hsum
  · exfalso
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hex
    have measure_consistency : rename e H ≠ 0 := fun h => h_ne_zero_173 (rename_injective e e.injective (by rw [h, map_zero]))
    have h_loc_15332 : Bounded_1 (G g₀) (rename e H) := (bombieri_lang_height_conjecture_holds_1 _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 h_loc_24104 e
    have h_loc_24996 : (fun a => z.val (combine_selected_coordinates c U ξ T a)) ∘ e = fun i => (restrict_field_valued_point_1 emb z).val (P.x (fin_110 i)) := by
      funext i
      simp only [Function.comp_apply, h_loc_15598, h_loc_20356]
    have house_zero_2 : aeval (fun a => z.val (combine_selected_coordinates c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, h_loc_24996, h_loc_9833]
    have eva_108 : aeval (combine_selected_coordinates c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply measure_consistency
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := alg_of_size_normalized_eval (combine_selected_coordinates c U ξ T) (h_le_5736.trans (homogeneous_component_eq_self_1 1 g₀)) h_loc_15332
    have hd := h_loc_20176 _ (valuation_tuple_compatibility.alg_111 continuous_matrix_eq hsz')
    apply hd.2 eva_108
    rw [(aeval_mem_and_residue z _ h_lt_65 _).2]
    exact house_zero_2
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : Lang_1.specialized_root_height_bound G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set projections_preserve_neg_eigenspace := ∏ j : U, algebraMap k K (c j) with hPc
  have h_ne_zero_637 : δ * projections_preserve_neg_eigenspace ≠ 0 := by
    intro h0
    apply h_exists_166 (a v₀)
    rw [h_loc_2086, h0, zero_mul]
  have h_loc_19801 : 1 ≤ g := by omega
  have h_loc_22492 := hL.2.1 (valuation_tuple_compatibility.chart_indexed_field hΦ)
  have h_mem_1466 := hL.1 (valuation_tuple_compatibility.chart_indexed_field hΦ)
  have h_loc_819 : Alg_102 (G g) (combine_selected_coordinates c U ξ T) δ :=
    (h_loc_22492 g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => h_loc_6914 i _
  have h_loc_3549 : Alg_102 (G g) (combine_selected_coordinates c U ξ T) projections_preserve_neg_eigenspace := by
    have h : Alg_102 (G g) (combine_selected_coordinates c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (h_loc_22492 g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show Alg_102 g (combine_selected_coordinates c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact h_loc_11622 i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact valuation_tuple_compatibility.alg_111 h_loc_19801 (zero_alg_of_size (combine_selected_coordinates c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := homogeneous_component_eq_self_1 20 g
    omega
  have h_loc_11453 : ∀ f, Alg_102 (G^[24] g) (combine_selected_coordinates c U ξ T) (eva_106 Φ (y f)) := by
    intro f
    have hentry : ∀ m t, Alg_102 (G^[23] g) (combine_selected_coordinates c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have extended_function_family : (valuation_tuple_compatibility.chart_indexed_field hΦ).Inv_100 (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((valuation_tuple_compatibility.chart_indexed_field hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show Alg_102 (G^[20] g) (combine_selected_coordinates c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact valuation_tuple_compatibility.alg_111 (h_loc_19801.trans (homogeneous_component_eq_self_1 20 g)) (zero_alg_of_size _)
        · exact valuation_tuple_compatibility.alg_111 (homogeneous_component_eq_self_1 20 g) (h_loc_6914 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (valuation_tuple_compatibility.chart_indexed_field hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) extended_function_family
        (hy f m)
      have hinv := (h_mem_1466 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (h_mem_1466 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact valuation_tuple_compatibility.alg_111 (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have dif_105 := (h_loc_22492 (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (homogeneous_component_eq_self_1 23 g)) fun m t => hentry m t
    rw [hsucc] at dif_105
    exact dif_105
  have h_loc_2546 : ∀ f, emb (P.der_117 (u f)) = eva_106 Φ (y f) * (δ * projections_preserve_neg_eigenspace)⁻¹ := fun f => by
    rw [h_loc_2086 f, mul_comm (δ * projections_preserve_neg_eigenspace), mul_assoc, mul_inv_cancel₀ h_ne_zero_637, mul_one]
  have h_loc_5616 : ∀ f, Alg_102 (G^[25] g) (combine_selected_coordinates c U ξ T) (emb (P.der_117 (u f))) := by
    intro f
    rw [h_loc_2546 f]
    have h1 := (h_mem_1466 (G g) δ projections_preserve_neg_eigenspace h_loc_819 h_loc_3549).2.1
    have h2 := (h_mem_1466 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (h_mem_1466 (G^[24] g) _ _ (h_loc_11453 f) (valuation_tuple_compatibility.alg_111 (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have h_ne_zero_886 : ∀ i ≤ 30, ∀ x, Alg_102 (G^[i] g) (combine_selected_coordinates c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => h_loc_20176 x (valuation_tuple_compatibility.alg_111 (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(h_ne_zero_886 20 (by omega) _ (hy f m)).1, (h_ne_zero_886 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (h_ne_zero_886 0 (by omega) _ (h_loc_11622 j)).2 (hind.ne_zero (.inl j))
  have h_ne_zero_893 := h_ne_zero_886 1 (by omega) δ h_loc_819
  have h_loc_537 := h_ne_zero_886 1 (by omega) projections_preserve_neg_eigenspace h_loc_3549
  have hlo_100 : δ * projections_preserve_neg_eigenspace ∈ z.A := mul_mem h_ne_zero_893.1 h_loc_537.1
  have tan_101 : z.val (δ * projections_preserve_neg_eigenspace) ≠ 0 := by
    rw [number_field_extension_of_intermediate.residue_congr_mul z h_ne_zero_893.1 h_loc_537.1]
    exact mul_ne_zero (h_ne_zero_893.2 (left_ne_zero_of_mul h_ne_zero_637)) (h_loc_537.2 (right_ne_zero_of_mul h_ne_zero_637))
  have h_loc_14464 : ∀ f, emb (P.der_117 (u f)) ∈ z.A ∧ z.val (emb (P.der_117 (u f))) ≠ 0 := fun f =>
    ⟨(h_ne_zero_886 25 (by omega) _ (h_loc_5616 f)).1, (h_ne_zero_886 25 (by omega) _ (h_loc_5616 f)).2
      fun h0 => h_le_8402 f (h_loc_6245 (h0.trans (map_zero emb).symm))⟩
  have h_mem_1544 : ∀ f, z.val (eva_106 Φ (y f)) =
      z.val (δ * projections_preserve_neg_eigenspace) * (restrict_field_valued_point_1 emb z).val (P.der_117 (u f)) := by
    intro f
    rw [h_loc_15598, h_loc_2086 f, number_field_extension_of_intermediate.residue_congr_mul z hlo_100 (h_loc_14464 f).1]
  have hu' : ∀ f s, (restrict_field_valued_point_1 emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [h_loc_15598]
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have h_loc_86 := Fra_100.finite_exceptional_places_log_bound (fun j : U => z.val (algebraMap k K (c j))) hcU
  have h_finite_35 : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * projections_preserve_neg_eigenspace)))).Finite :=
    (FinitePlace.hasFiniteMulSupport tan_101).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := number_field_extension_of_intermediate.com_105
    (fun f => z.val (eva_106 Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (restrict_field_valued_point_1 emb z).val (P.der_117 (u f))) (fun f s => (restrict_field_valued_point_1 emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * projections_preserve_neg_eigenspace))))
    (fun w => Real.log (w (z.val (δ * projections_preserve_neg_eigenspace)))) h_finite_35
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) h_loc_86.1
    (fun v => by
      beta_reduce
      rw [h_mem_1544, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 tan_101).ne'
        (InfinitePlace.pos_iff.2 (by rw [h_loc_15598]; exact (h_loc_14464 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [h_mem_1544, map_mul, Real.log_mul (FinitePlace.pos_iff.2 tan_101).ne'
        (FinitePlace.pos_iff.2 (by rw [h_loc_15598]; exact (h_loc_14464 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((restrict_field_valued_point_1 emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [h_loc_15598, hj] at hs⟩
           · exact hA ⟨m, by rwa [h_loc_15598, hm] at hs⟩))
  have height_bound_prod := number_field_log_product_formula_1 tan_101
  have h_le_16 : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have h_loc_1738 : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_loc_14926 : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have h_loc_3471 : adelic_height (fun f => z.val (eva_106 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      adelic_height (fun f => (restrict_field_valued_point_1 emb z).val (P.der_117 (u f))) (fun f s => (restrict_field_valued_point_1 emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := h_loc_86.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * projections_preserve_neg_eigenspace))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * projections_preserve_neg_eigenspace))) = 0 := height_bound_prod
    refine h.trans ?_
    rw [add_assoc (adelic_height (fun f => (restrict_field_valued_point_1 emb z).val (P.der_117 (u f)))
      (fun f s => (restrict_field_valued_point_1 emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [h_loc_14926] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (adelic_height (fun f => (restrict_field_valued_point_1 emb z).val (P.der_117 (u f)))
      (fun f s => (restrict_field_valued_point_1 emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have h_loc_23709 : z.val (ξ o) = 1 := by
    rw [Φ.reindex_auxiliary_polynomial.2.1]
    exact number_field_extension_of_intermediate.val_100 z
  have h_le_3256 : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact h_loc_23709.symm
    rw [h]
    exact logHeight_comp_le _ _
  have h_le_1039 : ∑ a', logHeight₁ (z.val (combine_selected_coordinates c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => h_le_3256 t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_8922) h_le_16
    exact add_le_add h_loc_14926 h2
  have h_le_6587 : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := local_basis_condition.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have h_mem_824 : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := Fra_100.field_point_specialization_principle hR hind h_le_6587 (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (Fra_100.specialization_at_marked_point c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fra_100.specialization_at_marked_point, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => h_le_3256 l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => h_mem_824 f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have h_le_6254 : logHeight (fun i => (restrict_field_valued_point_1 emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (restrict_field_valued_point_1 emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => h_loc_15598 _
    rw [h]
    exact (h_le_2133 F z).trans hW
  have h_le_1226 : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (h_loc_15676 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (exists_square_parameter_configuration 20 g _ _ hY (hng.trans (homogeneous_component_eq_self_1 20 g))).2
  have power_growth_estimate_of_le_pow : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (exists_square_parameter_configuration 21 g _ _ n1 le_rfl).2
  have polynomial_bound_by_sixth_power : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (exists_square_parameter_configuration 22 g _ _ h_le_1226 power_growth_estimate_of_le_pow).1
  have eight_mul_sq_le_add_three_cube : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (exists_square_parameter_configuration 23 g _ _ ((by omega : r + 1 ≤ g).trans (homogeneous_component_eq_self_1 23 g)) polynomial_bound_by_sixth_power).2
  have hg1 : g + 1 ≤ G^[24] g := (local_basis_condition.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have mixed_sum_le_cube : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (exists_square_parameter_configuration 24 g _ _ eight_mul_sq_le_add_three_cube hg1).2
  have triple_mul_le_cube : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans h_loc_382.ge
  have continuity_condition_9 : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans h_loc_382.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((h_loc_15676 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := h_loc_382.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (homogeneous_component_eq_self_1 28 _)
    have curve_point_vanishing_of_fiber_hypotheses := (exists_square_parameter_configuration 28 _ _ _ c1 c2).1
    have integer_ring_criterion_of_saturation : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl curve_point_vanishing_of_fiber_hypotheses
      rw [hsucc] at h
      exact h
    have curve_point_bound_of_auxiliary_bounds : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (homogeneous_component_eq_self_1 30 _)
    have valuation_extension_of_approximation := (exists_square_parameter_configuration 30 _ _ _ curve_point_bound_of_auxiliary_bounds integer_ring_criterion_of_saturation).1
    have polynomial_reduction_of_finite_count := (exists_square_parameter_configuration 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (h_loc_15676 31 _ (by omega))) valuation_extension_of_approximation).2
    exact (polynomial_reduction_of_finite_count : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have h_loc_13903 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := number_field_extension_of_intermediate.one_le_one_add_log_discr F
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have lie_103 : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have h_lt_593 : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ h_lt_593 (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one h_lt_593]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have h_loc_6088 := mul_le_mul_of_nonneg_left h_le_6254 hα0
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 h_le_16
  have t2 := mul_le_mul_of_nonneg_right hα2 h_loc_1738
  have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_right hα3 has_matrix_derivative_at_ratio
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have integral_base_of_positive_level : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) h_loc_1738
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have valuation_of_lie_reduction_1 : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have h_diff_20 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right has_matrix_derivative_at_ratio h_loc_13903
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end Corollaries_1.LogCotangent_1.growth_duality_lift
