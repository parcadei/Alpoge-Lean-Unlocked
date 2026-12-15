module

public import P.EtaleCoordinateChart_M09024

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial w_arith.V.EffectiveForm_1

private theorem polynomial_bounded_mono_2 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono_1 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, polynomial_bounded_mono_2 hb hg, h0⟩

private theorem quotient_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : Quo_100 g w x) (hg : g ≤ g') : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, polynomial_bounded_mono_2 ha hg, polynomial_bounded_mono_2 hb hg, h0, h1⟩

private theorem alg_106 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    Alg_102 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

private theorem is_algebraic_adjoin_of_alg_of_size {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : Alg_102 e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have int_109 : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (int_109 (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (wed_100 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (wed_100 i)

private theorem val_cons_1 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : Sea_100) :
    Sea_100.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + Sea_100.val x p := by
  simp [Sea_100.val]

private theorem val_184 {R : Type} [CommRing R] (x : ℕ → R) (p q : Sea_100) :
    Sea_100.val x (p ++ q) = Sea_100.val x p + Sea_100.val x q := by
  simp [Sea_100.val]

private theorem sea_101 {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → Sea_100) :
    Sea_100.val x (l.flatMap f) = (l.map fun a => Sea_100.val x (f a)).sum := by
  induction l with
  | nil => simp [Sea_100.val]
  | cons a l ih => rw [List.flatMap_cons, val_184, ih, List.map_cons, List.sum_cons]

private theorem eval_append_replicate {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : Sea_100)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    Sea_100.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      Sea_100.val x p * x N ^ k := by
  induction p with
  | nil => simp [Sea_100.val]
  | cons m p ih =>
    rw [List.map_cons, val_cons_1, val_cons_1, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem eval_monic_eq_pow_add_sum {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List Sea_100)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    Sea_100.val x (Sea_100.monic_of_monic_specializations N w) =
      x N ^ w.length + (w.zipIdx.map fun c => Sea_100.val x c.1 * x N ^ c.2).sum := by
  rw [Sea_100.monic_of_monic_specializations, val_cons_1, sea_101]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact eval_append_replicate x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem sum_zip_index_range {M : Type} [AddCommMonoid M] (r : ℕ → Sea_100) (F : Sea_100 → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem sum_abs_coeff_rename {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have height_linear_forms_le : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (height_linear_forms_le k b)

theorem integral_intermediate_field_criterion : bombieri_lang_degree_condition := by
  intro dual exists_bihomogeneous_coordinates h G G' hL hsize hS hmonic h_le_2274 h_arg_7148 g K ι _ _ _ a n Y w hcard hY hw htop
  classical
  obtain ⟨hG, hGG'⟩ := hL
  let c : Empty → K := fun k => k.elim
  let e : Fin (a + n) ≃ Fin a ⊕ Fin n := finSumFinEquiv.symm
  let T : Fin (a + n) → K := Y ∘ e
  have hT : AlgebraicIndependent ℚ T := hY.comp e e.injective
  have hTY : Set.range T = Set.range Y := e.surjective.range_comp Y
  let w' : (Fin a ⊕ Fin n) ⊕ ι → K := Sum.elim Y w
  have hmem : ∀ z : K, z ∈ gen w' := fun z => by
    change z ∈ gen (Sum.elim Y w)
    rw [htop]
    exact IntermediateField.mem_top
  have h_loc_19019 : ∀ l, Alg_102 g Y (w' l) := by
    rintro (j | l)
    · exact alg_of_size_mono_1 (alg_106 Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact is_algebraic_adjoin_of_alg_of_size hY (h_loc_19019 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have h_loc_7734 : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 h_loc_7734
  obtain ⟨D, h_loc_9241, h_loc_16134⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let prepend_coordinate_pair : w_arith.V.FieldWithFinitelyGeneratedSubfield :=
    { K := K
      κ := gen c
      local_field_condition_5 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := h_loc_9241
      dual := h_loc_16134 }
  have h_loc_17504 : Field.Sized_1 (3 * g + 1) prepend_coordinate_pair Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => alg_of_size_mono_1 (h_loc_19019 l) (by omega),
      fun i => alg_of_size_mono_1 (alg_106 Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, theta_pos_1, h_le_6269, h_loc_23711, scaled_root_bound, -, -, hrep⟩ := hmonic (3 * g + 1) prepend_coordinate_pair _ _ _ Y c w' h_loc_17504
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have h_loc_6446 : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have h_loc_6434 : x (a + n) = ϑ := by simp [x]
  let φ : Empty ⊕ Fin (a + n) → ℕ := Sum.elim (fun k => k.elim) fun i => (i : ℕ)
  have hφ : Function.Injective φ := by
    rintro (k | i) (k' | i') hii
    · exact k.elim
    · exact k.elim
    · exact k'.elim
    · exact congrArg Sum.inr (Fin.ext hii)
  have hxφ : x ∘ φ = Sum.elim c T := by
    funext k
    rcases k with k | i
    · exact k.elim
    · exact h_loc_6446 i
  have h_loc_16289 := fun k => (exists_bihomogeneous_coordinates [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using h_loc_16289
  let exists_bounded_analytic_order : List Sea_100 := (List.range W.natDegree).map r
  have h_mem_558 : ∀ p ∈ exists_bounded_analytic_order, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have wed_100 : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ wed_100)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have com_102 : ∀ k, Sea_100.val x (r k) = eval_nested_mv_polynomial c T (W.coeff k) := by
    intro k
    rw [(exists_bihomogeneous_coordinates (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (Sea_100.monic_of_monic_specializations (a + n) exists_bounded_analytic_order).val x = 0 := by
    rw [eval_monic_eq_pow_add_sum x (a + n) exists_bounded_analytic_order h_mem_558, sum_zip_index_range r (fun p k => Sea_100.val x p * x (a + n) ^ k)]
    simp only [exists_bounded_analytic_order, List.length_map, List.length_range, com_102, h_loc_6434]
    have h1 : eval_polynomial_mv_polynomial c T ϑ W = 0 := scaled_root_bound
    rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_loc_23711.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext h_loc_6446
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have h_mem_1944 : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [h_loc_6446] using h1
  have h_le_6918 : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [h_loc_6434] using h1
  have h_mem_1072 : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact h_mem_1944 i
  have h_loc_2962 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), eval_polynomial_mv_polynomial c T ϑ p ∈ L := by
    intro p
    rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ h_mem_1072 _) (pow_mem h_le_6918 _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := h_mem_1944 (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, tan_101, h_loc_5649⟩ := hrep (3 * g + 1) le_rfl (w l)
        (alg_of_size_mono_1 (hw l) (by omega))
      have hwl : w l = eval_polynomial_mv_polynomial c T ϑ p / eval_nested_mv_polynomial c T q :=
        eq_div_of_mul_eq tan_101 (by rw [mul_comm]; exact h_loc_5649)
      change w l ∈ L
      rw [hwl]
      exact div_mem (h_loc_2962 p) (eval₂_mem L _ h_mem_1072 q)
  have h_le_1 : W.natDegree ≤ G (3 * g + 1) := h_le_6269.1
  have h_le_2616 : Encodable.encode (a, n, exists_bounded_analytic_order) ≤ G (g + G (3 * g + 1)) := by
    refine h_le_2274 _ a n exists_bounded_analytic_order ?_ ?_
    · simp only [exists_bounded_analytic_order, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, sum_abs_coeff_rename φ hφ]
        exact (h_le_6269.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (h_le_6269.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := h_mem_558 _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, exists_bounded_analytic_order) with hi₀
  have h_le_1079 : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : height_index_test i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec h_le_1079
  simp only [height_index_test, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, nonvanishing_on_closed_ball_of_frequently, h_loc_20200⟩ := (Option.any_eq_true _ _).1 hspec
  have h_loc_19099 : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 nonvanishing_on_closed_ball_of_frequently)
  have key := h_arg_7148 a n exists_bounded_analytic_order cl h_loc_20200 K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, blo_104, A, hcomp, hA⟩ := key
  have height_linear_forms_le : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using maj_100 hG (Nat.zero_le m) b
  have h_le_8751 : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have h_le_777 : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (h_le_8751 g)
    have h2 : g ≤ G (G g) := height_linear_forms_le 2 g
    have h3 := h_le_8751 (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have h_finite_41 : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) h_le_777
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact maj_100 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have h_loc_13642 : G (Encodable.encode cl) ≤ B := by
    rw [h_loc_19099]
    exact hG.1 (h_le_1079.trans (hG.1 h_le_2616))
  have h_lt_646 : ∀ z, z ≤ B → z ≤ G' g := fun z hz => h_finite_41 z (hz.trans (height_linear_forms_le 1 B))
  have h_le_7124 : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (height_linear_forms_le 3 g₂)
  let E : FinitelyIndexedField := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), Alg_102 B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, h_loc_6446]
      exact alg_of_size_mono_1 (alg_106 Y (e i)) (by have := h_le_8751 (3 * g + 1); omega)
    · rw [Fin.val_last, h_loc_6434]
      exact alg_of_size_mono_1 theta_pos_1 h_le_7124
  refine ⟨J, blo_104.trans (h_lt_646 _ h_loc_13642), A, hcomp, fun j => ⟨h_lt_646 _ ((hA j).1.trans h_loc_13642),
    fun i => ?_, fun i => polynomial_bounded_mono_2 ((hA j).2.2.1 i) (h_lt_646 _ h_loc_13642),
    polynomial_bounded_mono_2 (hA j).2.2.2 (h_lt_646 _ h_loc_13642)⟩⟩
  have hq : Quo_100 B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    quotient_size_mono ((hA j).2.1 i) h_loc_13642
  exact alg_of_size_mono_1 ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (h_finite_41 _ le_rfl)

end w_arith.V.SchemeSetting_1
