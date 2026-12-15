module
public import P.GrowthDualityHypotheses_M48503
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.lifted_polynomial_growth
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem effective_form_bounded_mono_1 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_rename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) :
    Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  exact ⟨H, h_ne_zero_173, effective_form_bounded_mono_1 h h_loc_24104, h_loc_17913⟩

private theorem aeval_comp_ring_hom {σ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (u : σ → K₁) (H : MvPolynomial σ ℤ) : aeval (f ∘ u) H = f (aeval u H) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem alg_108 {σ τ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (e : σ → τ) (he : Function.Injective e) {g : ℕ} {v : σ → K₁} {w : τ → K₂}
    (hw : ∀ i, w (e i) = f (v i)) {x : K₁}
    (h : Alg_102 g v x) : Alg_102 g w (f x) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := h
  refine ⟨rename (Option.map e) H, ?_, bounded_rename h_loc_24104 _, ?_⟩
  · exact (rename_injective _ (Option.map_injective he)).ne_iff.2 h_ne_zero_173
  · rw [aeval_rename]
    have : (fun o : Option τ => o.elim (f x) w) ∘ Option.map e = f ∘ fun o : Option σ => o.elim x v := by
      funext o; cases o <;> simp [hw]
    rw [this, aeval_comp_ring_hom, h_loc_17913, map_zero]

private theorem alg_106 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : Alg_102 2 y (y i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 ((X_injective (R := ℤ)).ne (by simp)), ?_, by simp⟩
  have h1 := (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 none
  have h2 := (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 (some i)
  have h3 := (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 1 (X (some i)) (X none)).2.2.2.2.1 h2
  simpa [sub_eq_add_neg] using (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 h1 h3

private theorem aeval_option_eq_eval {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem total_degree_eval_linear_le {R S σ τ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* MvPolynomial τ S) (hf : ∀ r, (f r).totalDegree = 0) (v : σ → MvPolynomial τ S)
    (wed_100 : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (eval₂Hom f v p).totalDegree ≤ p.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  calc _ ≤ (f (p.coeff a)).totalDegree + (∏ i ∈ a.support, v i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ a.support, a i := by
        rw [hf]
        refine Nat.add_le_add_left ((totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (wed_100 i))
    _ ≤ p.totalDegree := by simpa [Finsupp.sum] using le_totalDegree ha

private theorem polynomial_relation_specialization_1 {E K n : Type} [Field E] [Field K] [Algebra E K] (ζ : n → K) (T : Finset n)
    (P : MvPolynomial n E) (L : MvPolynomial T E) (W : Polynomial (MvPolynomial T E))
    (scaled_root_bound : W.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0)
    (hx : aeval (fun t : T => ζ t) L * aeval ζ P ≠ 0) (L' : Type) [Field L'] [Algebra E L'] (y : n → L')
    (hy : is_specialization_over E ζ y) (hH : aeval (fun t : T => y t) W.trailingCoeff ≠ 0) : aeval y P ≠ 0 := by
  intro hP
  obtain ⟨m, hm⟩ : ∃ m, m = W.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ W :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have tan_101 : q.coeff 0 = W.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have h_loc_6467 : q.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at scaled_root_bound
    exact (mul_eq_zero.1 scaled_root_bound).resolve_left (pow_ne_zero _ hx)
  have key : ∀ {A : Type} [CommRing A] [Algebra E A] (v : n → A),
      aeval v ((q.map (rename (Subtype.val : T → n)).toRingHom).eval (rename Subtype.val L * P)) =
        q.eval₂ (aeval fun t : T => v t).toRingHom (aeval v (rename Subtype.val L * P)) := by
    intro A _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := key ζ
  rw [map_mul, aeval_rename] at h1
  have h2 := hy _ (h1.trans h_loc_6467)
  rw [key, map_mul, hP, mul_zero, Polynomial.eval₂_at_zero, tan_101] at h2
  exact hH h2

private theorem exponent_le_total_degree {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem card_support_le_of_homogeneous {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((exponent_le_total_degree _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

private theorem independent_subset_degree_bound {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {E K n : Type} [Field E]
    [CharZero E] [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hind : AlgebraicIndependent E fun t : T => ζ t)
    (hsize : ∀ l, Alg_102 g (fun t : T => ζ t) (ζ l)) (P : MvPolynomial n E) (hd : P.totalDegree ≤ d)
    [CharZero K] :
    ∃ (W : Polynomial (MvPolynomial (P.support ⊕ T) ℚ)) (L : MvPolynomial T ℤ), W.Monic ∧
      (∀ k, (W.coeff k).totalDegree ≤ G^[5] (g + d + 1)) ∧ aeval (fun t : T => ζ t) L ≠ 0 ∧
      W.eval₂ (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
          (Sum.elim X fun t : T => C (ζ t)))
        (C (aeval (fun t : T => ζ t) L) *
          ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) = 0 := by
  classical
  set b := g + d + 1
  have hgb : g ≤ b := by omega
  have h_loc_16367 : AlgebraicIndependent ℚ fun t : T => ζ t := hind.restrictScalars (algebraMap ℚ E).injective
  have h_loc_15235 : AlgebraicIndependent ℤ fun t : T => ζ t := hind.restrictScalars (algebraMap ℤ E).injective_int
  have hrel : ∀ l, ∃ R : MvPolynomial (Option T) ℤ, R ≠ 0 ∧ Bounded_1 g R ∧
      aeval (fun o : Option T => o.elim (ζ l) fun t : T => ζ t) R = 0 := hsize
  choose R hlo_118 hRb h_loc_15028 using hrel
  set c : n → MvPolynomial T ℤ := fun l => (optionEquivLeft ℤ T (R l)).leadingCoeff with hc
  have hc0 : ∀ l, aeval (fun t : T => ζ t) (c l) ≠ 0 := by
    intro l h
    have eva_108 : c l ≠ 0 := by
      simp only [hc, ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => hlo_118 l ((optionEquivLeft ℤ T).injective (h.trans (map_zero _).symm))
    exact eva_108 ((injective_iff_map_eq_zero _).1 h_loc_15235 _ h)
  have hcb : ∀ l, Bounded_1 g (c l) := fun l =>
    ((bombieri_lang_height_conjecture_holds_1 T T g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (R l) (hRb l)).2 _
  set to_laurent_series : MvPolynomial T ℤ := (∏ l, c l) ^ d with h_loc_23182
  have h_loc_916 : aeval (fun t : T => ζ t) to_laurent_series ≠ 0 := by
    simp only [h_loc_23182, map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc0 l)
  let A := MvPolynomial P.support K
  obtain ⟨K', _, ι, hι⟩ : ∃ (K' : Type) (_ : Field K'), ∃ ι : A →+* K', Function.Injective ι :=
    ⟨FractionRing A, inferInstance, algebraMap A (FractionRing A), IsFractionRing.injective _ _⟩
  haveI : CharZero K' := (RingHom.charZero_iff hι).1 inferInstance
  let y : P.support ⊕ T → K' := Sum.elim (fun s => ι (X s)) fun t => ι (C (ζ t))
  have hy : AlgebraicIndependent ℚ y := by
    have h1 := AlgebraicIndependent.sumElim_comp h_loc_16367 (MvPolynomial.algebraicIndependent_X P.support K)
    have key : ∀ p : MvPolynomial (P.support ⊕ T) ℚ,
        aeval y p = ι (aeval (Sum.elim X (algebraMap K A ∘ fun t : T => ζ t)) p) := by
      intro p
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      · exact RingHom.ext_rat _ _
      · funext i
        cases i <;> rfl
    show Function.Injective (aeval y)
    intro p q hpq
    exact h1 (hι (by rw [← key, ← key]; exact hpq))
  let NaturalMatrixEmbedding : FinitelyIndexedField := { K := K', τ := P.support ⊕ T, y := y, indep := hy }
  let w : n ⊕ P.support → K' := Sum.elim (fun l => ι (C (ζ l))) fun s => ι (X s)
  have h_le_2863 : 2 ≤ G^[3] b := le_trans (by norm_num) ((hG.thousand_le_majorant b).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
  have hw : ∀ i, Alg_102 (G^[3] b) NaturalMatrixEmbedding.y (w i) := by
    rintro (l | s)
    · exact alg_111 (hgb.trans (hG.le_iterate_of_growth 3 b))
        (alg_108 (ι.comp C) Sum.inr Sum.inr_injective (fun _ => rfl) (hsize l))
    · exact alg_111 h_le_2863 (alg_106 y (Sum.inl s))
  set xA : A := C (aeval (fun t : T => ζ t) to_laurent_series) *
    ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))
    with hxA
  let a : MvPolynomial (n ⊕ P.support) ℤ := rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) to_laurent_series *
    ∑ s : P.support, X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))
  have haw : aeval w a = ι xA := by
    have e1 : aeval w (rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) to_laurent_series) =
        ι (C (aeval (fun t : T => ζ t) to_laurent_series)) := by
      rw [aeval_rename]
      exact aeval_comp_ring_hom (ι.comp C) (fun t : T => ζ t) to_laurent_series
    have e2 : ∀ s : P.support, aeval w (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))) =
        ι (X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) := by
      intro s
      rw [map_mul, aeval_X, aeval_rename, map_mul]
      congr 1
      rw [show w ∘ Sum.inl = (ι.comp C) ∘ ζ from rfl, aeval_comp_ring_hom]
      simp [aeval_monomial]
    simp only [a, hxA, map_mul, map_sum, e1, e2]
  have hS := card_support_le_of_homogeneous P hn hd
  have hab : Bounded_1 (G^[3] b) a := by
    have height_bound_prod := ((bombieri_lang_height_conjecture_holds_1 T n g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ c fun l _ => hcb l).2
    have ten_101 := (bombieri_lang_height_conjecture_holds_1 T T (Finset.univ.card * g) 0 (∏ l, c l) 0).2.2.2.2.2.2.2.1 height_bound_prod d
    have h_loc_25116 := bounded_rename ten_101 fun t : T => (Sum.inl t.1 : n ⊕ P.support)
    have h_loc_5629 : ∀ s : P.support, Bounded_1 (1 + d)
        (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ)) :
          MvPolynomial (n ⊕ P.support) ℤ) := by
      intro s
      have hm : Bounded_1 d (monomial (s : n →₀ ℕ) (1 : ℤ)) :=
        ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (le_totalDegree s.2).trans hd,
          by simp [support_monomial, Nat.one_le_two_pow]⟩
      exact (bombieri_lang_height_conjecture_holds_1 (n ⊕ P.support) n 1 d _ _).2.2.2.2.2.2.1
        ((bombieri_lang_height_conjecture_holds_1 (n ⊕ P.support) n 1 1 0 0).2.2.1 _) (bounded_rename hm Sum.inl)
    have hsum := ((bombieri_lang_height_conjecture_holds_1 (n ⊕ P.support) P.support (1 + d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun s _ => h_loc_5629 s).1
    have hmul := (bombieri_lang_height_conjecture_holds_1 (n ⊕ P.support) n _ _ _ _).2.2.2.2.2.2.1 h_loc_25116 hsum
    refine effective_form_bounded_mono_1 ?_ hmul
    simp only [Finset.card_univ]
    have h1 : Fintype.card n * g ≤ G^[1] b := hG.mat_101 (i := 0) (hn.trans hgb) hgb
    have h2 : d * (Fintype.card n * g) ≤ G^[2] b := hG.mat_101 (hG.up (i := 0) (by omega : d ≤ b) (by norm_num)) h1
    have h3 : Fintype.card P.support ≤ G^[1] b := hS.trans (hG.pow_le_span_bounded_monomials (i := 0) (by omega : d + 1 ≤ b) hgb)
    have h4 : 1 + d + Fintype.card P.support ≤ G^[2] b :=
      hG.lev_100 (hG.up (i := 0) (by omega : 1 + d ≤ b) (by norm_num)) h3
    exact hG.lev_100 h2 h4
  have hq : Quo_100 (G^[3] b) w (ι xA) :=
    ⟨a, 1, hab, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [haw]⟩
  have hx := (hL.2.1 NaturalMatrixEmbedding (G^[3] b) (n ⊕ P.support)).1 w (ι xA) hw hq
  rw [← Function.iterate_succ_apply' G 3 b] at hx
  let c₀ : Empty → K' := fun i => i.elim
  have hcard : Fintype.card (P.support ⊕ T) ≤ G^[4] b := by
    rw [Fintype.card_sum]
    have hT : Fintype.card T ≤ G^[1] b :=
      ((Fintype.card_subtype_le _).trans (hn.trans hgb)).trans (hG.le_iterate_of_growth 1 b)
    exact hG.up (hG.lev_100 (hS.trans (hG.pow_le_span_bounded_monomials (i := 0) (by omega : d + 1 ≤ b) hgb)) hT) (by norm_num)
  have extended_function_family : NaturalMatrixEmbedding.Inv_100 (G^[4] b) y :=
    ⟨hcard, hcard, fun i => alg_111 (h_le_2863.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)) (alg_106 y i)⟩
  have h_loc_6766 : NaturalMatrixEmbedding.Inv_100 (G^[4] b) c₀ := ⟨hcard, by simp, fun i => i.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c₀) (Set.range y)) (ι xA) := by
    set RationalSymplecticTransport := Algebra.adjoin (gen c₀) (Set.range y)
    let θ : MvPolynomial T ℤ →+* RationalSymplecticTransport :=
      eval₂Hom (Int.castRingHom RationalSymplecticTransport) fun t => ⟨y (Sum.inr t), Algebra.subset_adjoin ⟨_, rfl⟩⟩
    have hθ : ∀ p, ((θ p : RationalSymplecticTransport) : K') = ι (C (aeval (fun t : T => ζ t) p)) := by
      intro p
      have e : (RationalSymplecticTransport.val.toRingHom.comp θ) = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
        MvPolynomial.ringHom_ext (fun r => by simp [θ]) fun t => by simp [θ, y]
      exact RingHom.congr_fun e p
    have hζ : ∀ l, IsIntegral RationalSymplecticTransport ((θ (c l) : K') * ι (C (ζ l))) := by
      intro l
      have eva_108 : θ (c l) ≠ 0 := fun h => hc0 l (C_injective P.support K (hι
        (show ι (C (aeval (fun t : T => ζ t) (c l))) = ι (C 0) by rw [← hθ, h]; simp)))
      have exi_115 : ((optionEquivLeft ℤ T (R l)).map θ).eval₂ (algebraMap RationalSymplecticTransport K') (ι (C (ζ l))) = 0 := by
        rw [Polynomial.eval₂_map]
        have e : (algebraMap RationalSymplecticTransport K').comp θ = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
          RingHom.ext hθ
        rw [e, show ι (C (ζ l)) = (ι.comp C) (ζ l) from rfl, ← Polynomial.hom_eval₂, ← aeval_option_eq_eval,
          h_loc_15028 l, map_zero]
      have h := (algebraMap RationalSymplecticTransport K').isIntegralElem_leadingCoeff_mul _ _ exi_115
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero θ (p := optionEquivLeft ℤ T (R l)) eva_108] at h
      exact h
    have hℓ : ∀ l, IsIntegral RationalSymplecticTransport ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) := by
      intro l
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm (θ (c l) : K'), mul_assoc]
      exact (IsIntegral.prod _ fun l' _ => isIntegral_algebraMap (R := RationalSymplecticTransport) (x := θ (c l'))).mul (hζ l)
    have h_mem_2005 : ι xA = ∑ s : P.support, ι (X s) *
        ((∏ l, (θ (c l) : K')) ^ (d - (s : n →₀ ℕ).sum fun _ e => e) *
        ∏ l ∈ (s : n →₀ ℕ).support, ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) ^ (s : n →₀ ℕ) l) := by
      have h_loc_21484 : ι (C (aeval (fun t : T => ζ t) to_laurent_series)) = (∏ l, (θ (c l) : K')) ^ d := by
        simp only [h_loc_23182, map_pow, map_prod, hθ]
      rw [hxA, map_mul, h_loc_21484, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, mul_left_comm]
      congr 1
      have hs : ((s : n →₀ ℕ).sum fun _ e => e) ≤ d := (le_totalDegree s.2).trans hd
      rw [Finset.prod_congr rfl fun l _ => mul_pow _ _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← mul_assoc, ← pow_add]
      have hs' : d - ((s : n →₀ ℕ).sum fun _ e => e) +
          ∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l = d := by
        rw [show (∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l) = (s : n →₀ ℕ).sum fun _ e => e
          from rfl]
        omega
      rw [hs']
      congr 1
      simp [aeval_monomial, Finsupp.prod, map_prod]
    rw [h_mem_2005]
    refine IsIntegral.sum _ fun s _ => ?_
    refine (isIntegral_algebraMap (R := RationalSymplecticTransport)
      (x := (⟨ι (X s), Algebra.subset_adjoin ⟨Sum.inl s, rfl⟩⟩ : RationalSymplecticTransport))).mul ?_
    exact ((IsIntegral.prod _ fun l _ => isIntegral_algebraMap (R := RationalSymplecticTransport) (x := θ (c l))).pow _).mul
      (IsIntegral.prod _ fun l _ => (hℓ l).pow _)
  obtain ⟨W₀, h_arg_3228, -, h_arg_8370, h_arg_12951⟩ :=
    hL.2.2.2.2.2.2.2.2.2.2.1 NaturalMatrixEmbedding (G^[4] b) Empty (P.support ⊕ T) c₀ y (ι xA) h_loc_6766 extended_function_family hx hint
  have hbot : gen c₀ ≤ ⊥ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, _⟩; exact i.elim)
  let ρ : gen c₀ →+* ℚ :=
    (IntermediateField.botEquiv ℚ K').toRingHom.comp (IntermediateField.inclusion hbot).toRingHom
  have hρ : ∀ r : gen c₀, (r : K') = algebraMap ℚ K' (ρ r) := by
    intro r
    have e := (IntermediateField.botEquiv ℚ K').symm_apply_apply (IntermediateField.inclusion hbot r)
    rw [IntermediateField.botEquiv_symm] at e
    have e' := congrArg (fun z : (⊥ : IntermediateField ℚ K') => (z : K')) e
    simpa [ρ] using e'.symm
  refine ⟨W₀.map (MvPolynomial.map ρ), to_laurent_series, h_arg_3228.map _, fun k => ?_, h_loc_916, ?_⟩
  · have is_unit_of_matrix_base_change : (MvPolynomial.map ρ : MvPolynomial (P.support ⊕ T) (gen c₀) →+* _) =
        eval₂Hom (C.comp ρ) X := MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
    rw [Polynomial.coeff_map, is_unit_of_matrix_base_change]
    have h5 : G (G^[4] b) = G^[5] b := (Function.iterate_succ_apply' G 4 b).symm
    exact (total_degree_eval_linear_le (C.comp ρ) (fun r => by simp) X (fun i => by simp) _).trans
      (h5 ▸ (h_arg_8370 k).1)
  · apply hι
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert h_arg_12951 using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C]
      rw [IntermediateField.algebraMap_apply, hρ r]
      exact RingHom.congr_fun (RingHom.ext_rat ((ι.comp C).comp (algebraMap ℚ K)) (algebraMap ℚ K')) (ρ r)
    · cases i <;> simp [y, NaturalMatrixEmbedding]

theorem independent_family_degree_bound {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {E K n : Type} [Field E] [CharZero E]
    [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ} (hn : Fintype.card n ≤ g)
    (hind : AlgebraicIndependent E fun t : T => ζ t) (hsize : ∀ l, Alg_102 g (fun t : T => ζ t) (ζ l))
    (P : MvPolynomial n E) (hd : P.totalDegree ≤ d) (hP : aeval ζ P ≠ 0) :
    ∃ H : MvPolynomial T E, H ≠ 0 ∧ H.totalDegree ≤ G^[20] (g + d + 1) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (y : n → L), is_specialization_over E ζ y →
        aeval (fun t : T => y t) H ≠ 0 → aeval y P ≠ 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨W, L, hW, h_le_1, h_lt_325, hWx⟩ := independent_subset_degree_bound hG hL ζ T hn hind hsize P hd
  let φ : MvPolynomial (P.support ⊕ T) ℚ →+* MvPolynomial T E :=
    eval₂Hom ((C : E →+* MvPolynomial T E).comp (algebraMap ℚ E)) (Sum.elim (fun s => C (P.coeff s)) X)
  let L₁ : MvPolynomial T E := MvPolynomial.map (algebraMap ℤ E) L
  have hL₁ : aeval (fun t : T => ζ t) L₁ = aeval (fun t : T => ζ t) L := aeval_map_algebraMap E _ L
  refine ⟨(W.map φ).trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 (hW.map φ).ne_zero, ?_, ?_⟩
  · rw [Polynomial.trailingCoeff, Polynomial.coeff_map]
    refine (total_degree_eval_linear_le _ (fun r => by simp) _ (by rintro (_ | _) <;> simp) _).trans ?_
    exact (h_le_1 _).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  · intro L' _ _ y hy hH
    refine polynomial_relation_specialization_1 ζ T P L₁ (W.map φ) ?_ (by rw [hL₁]; exact mul_ne_zero h_lt_325 hP) L' y hy hH
    let ev : MvPolynomial P.support K →+* K := (aeval fun s : P.support => algebraMap E K (P.coeff s)).toRingHom
    have exi_115 := congrArg ev hWx
    rw [map_zero, Polynomial.hom_eval₂] at exi_115
    have hcomp : ev.comp (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
        (Sum.elim X fun t : T => C (ζ t))) = (aeval fun t : T => ζ t).toRingHom.comp φ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [ev, φ]
      · cases i <;> simp [ev, φ]
    have com_102 : ev (C (aeval (fun t : T => ζ t) L) *
        ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) =
          aeval (fun t : T => ζ t) L₁ * aeval ζ P := by
      simp only [ev, hL₁, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X]
      congr 1
      conv_rhs => rw [P.as_sum, map_sum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [aeval_monomial, mul_comm]
    rw [Polynomial.eval₂_map, ← hcomp, ← com_102]
    exact exi_115

end Corollaries_1.LogCotangent_1.lifted_polynomial_growth
