module
public import P.UniformSectionFrameBounds_M55377
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M74021
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

namespace algebraic_bound_lifting

theorem derivation_mv_polynomial_aeval {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
    (D : Derivation R A A) (v : σ → A) (P : MvPolynomial σ R) :
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ R)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := R) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

theorem polynomial_substitution_chain_rule {R ι σ : Type} [CommRing R] [Algebra R ℚ] [Fintype ι] [Fintype σ]
    (φ : σ → MvPolynomial ι ℚ) (P : MvPolynomial σ R) (x v : ι → ℚ) :
    ∑ l, v l * aeval x (pderiv l (aeval φ P)) =
      ∑ o, aeval x (aeval φ (pderiv o P)) * ∑ l, v l * aeval x (pderiv l (φ o)) := by
  have h : ∀ l, pderiv l (aeval φ P) = ∑ o, aeval φ (pderiv o P) * pderiv l (φ o) := fun l =>
    derivation_mv_polynomial_aeval ((pderiv l : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).restrictScalars R) φ P
  simp_rw [h, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun l _ => by ring

theorem sum_pderiv_variable {ι : Type} [Fintype ι] [DecidableEq ι] (x v : ι → ℚ) (i : ι) :
    ∑ l, v l * aeval x (pderiv l (X i : MvPolynomial ι ℚ)) = v i := by
  rw [Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne (Ne.symm h)]; simp) (by simp)]
  simp

theorem eq_constant_of_pderiv_zero {σ F : Type} [Field F] [CharZero F] {p : MvPolynomial σ F}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  refine totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_eq_zero_iff σ p).mpr fun m hm i => ?_)
  by_contra hi
  have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  have h0 : (0 : MvPolynomial σ F).coeff (m - Finsupp.single i 1) = 0 := by simp
  rw [h i, h0, h1] at this
  have hpos : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact mul_ne_zero (mem_support_iff.mp hm) hpos this.symm

theorem total_degree_pderiv_add_one_le_2 {σ F : Type} [Field F] {i : σ} {p : MvPolynomial σ F} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := fun m hm => by
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem exists_vanishing_iterated_partial {ι F : Type} [Field F] [CharZero F] (p : ι → F) :
    ∀ (n : ℕ) (H : MvPolynomial ι F), H.totalDegree ≤ n → H ≠ 0 → eval p H = 0 →
      ∃ ℓ : List ι, ℓ.length ≤ n ∧ eval p (ℓ.foldr (fun i P => pderiv i P) H) = 0 ∧
        ∃ j, eval p (pderiv j (ℓ.foldr (fun i P => pderiv i P) H)) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro H hd hH hp
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    rw [hc, eval_C] at hp
    exact absurd (by rw [hc, hp, map_zero]) hH
  | succ n ih =>
    intro H hd hH hp
    by_cases hj : ∃ j, eval p (pderiv j H) ≠ 0
    · exact ⟨[], by simp, by simpa using hp, by simpa using hj⟩
    push Not at hj
    obtain ⟨j, hj'⟩ : ∃ j, pderiv j H ≠ 0 := by
      by_contra hc
      push Not at hc
      have hC := eq_constant_of_pderiv_zero hc
      rw [hC, eval_C] at hp
      exact hH (by rw [hC, hp, map_zero])
    obtain ⟨ℓ, hl, h0, k, hk⟩ := ih (pderiv j H) (by have := total_degree_pderiv_add_one_le_2 hj'; omega) hj' (hj j)
    refine ⟨ℓ ++ [j], by simp; omega, ?_, k, ?_⟩
    · simpa [List.foldr_append] using h0
    · simpa [List.foldr_append] using hk

variable {K F : Type} [Field K] [Field F]

theorem val_eq_hom (z : FieldValuedPoint K F) (a : z.A) : z.val a = z.φ a := by
  simp [FieldValuedPoint.val]

theorem specialize_mv_polynomial (z : FieldValuedPoint K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  let w' : σ → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w P = ((aeval w' P : z.A) : K) :=
    (MvPolynomial.comp_aeval_apply w' (z.A.subtype.toIntAlgHom) P).symm
  refine ⟨h1 ▸ (aeval w' P).2, ?_⟩
  rw [h1, val_eq_hom]
  have h2 := MvPolynomial.comp_aeval_apply w' (z.φ.toIntAlgHom) P
  simp only [RingHom.toIntAlgHom_apply] at h2
  have h3 : (fun i => z.φ (w' i)) = z.val ∘ w := funext fun i => (val_eq_hom z (w' i)).symm
  rw [h2, h3]

theorem valuation_sum_mul (z : FieldValuedPoint K F) {σ : Type} [Fintype σ] (a b : σ → K) (ha : ∀ o, a o ∈ z.A)
    (hb : ∀ o, b o ∈ z.A) : z.val (∑ o, a o * b o) = ∑ o, z.val (a o) * z.val (b o) := by
  have : ∑ o, a o * b o = ((∑ o, (⟨a o, ha o⟩ : z.A) * ⟨b o, hb o⟩ : z.A) : K) := by simp
  rw [this, val_eq_hom, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_mul, ← val_eq_hom, ← val_eq_hom]

theorem val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [show (1 : K) = ((1 : z.A) : K) from rfl, val_eq_hom, map_one]

theorem place_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [show (0 : K) = ((0 : z.A) : K) from rfl, val_eq_hom, map_zero]

theorem det_mem_and_map_1 (z : FieldValuedPoint K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  rw [h1, val_eq_hom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M']
  exact (val_eq_hom z _).symm


theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem bounded_coordinates_of_surjective {σ τ F : Type} [Field F] [NumberField F] {e : ℕ} {R : ℝ} (f : σ → τ)
    (hf : Function.Injective f) (v : τ → F) (h : bounded_field_coordinates e R (v ∘ f)) : bounded_field_coordinates e R v := by
  classical
  obtain ⟨H, hH, hd, hc, exi_115⟩ := h
  have hR : 0 ≤ R := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hH)
    exact (ht_nonneg_of_number_field _).trans (hc α)
  refine ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    (totalDegree_rename_le f H).trans hd, fun m => ?_, by rw [eval_rename]; exact exi_115⟩
  by_cases hm : ∃ α, Finsupp.mapDomain f α = m
  · obtain ⟨α, rfl⟩ := hm
    rw [coeff_rename_mapDomain f hf]
    exact hc α
  · push Not at hm
    rw [coeff_rename_eq_zero f H m fun α hα => absurd hα (hm α), height_zero]
    exact hR

theorem alg_111 {τ A : Type} [CommRing A] {y : τ → A} {x : A} {a b : ℕ} (hx : Alg_102 a y x)
    (hab : a ≤ b) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono hab hb, he⟩

theorem alg_of_size_int_cast_1 {τ A : Type} [CommRing A] (y : τ → A) (n : ℤ) (hn : n.natAbs ≤ 2) :
    Alg_102 2 y (n : A) := by
  refine ⟨X none - C n, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => n + 1) h
    simp at this
  · rw [sub_eq_add_neg]
    exact bombieri_lang_height_conjecture_1.bounded_add_2 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable none)
      (bombieri_lang_height_conjecture_1.bounded_neg (bombieri_lang_height_conjecture_1.bounded_int_const (by simpa using hn)))

theorem alg_106 {τ A : Type} [CommRing A] (y : τ → A) (i : τ) : Alg_102 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact bombieri_lang_height_conjecture_1.bounded_add_2 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable none)
      (bombieri_lang_height_conjecture_1.bounded_neg (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (some i)))

theorem independent_derivatives_of_algebraic_independence (h_loc_6143 : FieldExtensionData.valuation_compatibility_with_absolute_values) (h_arg_12540 : weighted_order_bound.directional_derivative_nonneg_criterion.arithmetic_field_extension_condition)
    (X : FieldWithFinitelyGeneratedSubfield) {b : ℕ} (t : Fin b → X.K) (ht : AlgebraicIndependent X.κ t) :
    LinearIndependent X.K (fun k l => X.D l (t k)) := by
  classical
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
  obtain ⟨D', hD'⟩ := h_loc_6143 X.K X.κ S Subtype.val hB
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := h_arg_12540 X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hinj := ht.injective
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hl : ∀ l, ∑ k', a k' * X.D l (t k') = 0 := fun l => by
    simpa using congrFun ha l
  set E := D' ⟨t k, hS ⟨k, rfl⟩⟩
  have hE : ∀ k', E (t k') = ∑ j, E (X.T j) * X.D j (t k') := fun k' => by
    conv_lhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad E fun x hx => hD'.1 _ x hx]
    simp
  have hδ : ∀ k', E (t k') = if k = k' then 1 else 0 := fun k' => by
    have := hD'.2 ⟨t k, hS ⟨k, rfl⟩⟩ ⟨t k', hS ⟨k', rfl⟩⟩
    simp only at this
    rw [this]
    congr 1
    exact propext ⟨fun h => hinj (Subtype.ext_iff.1 h), fun h => by rw [h]⟩
  calc a k = ∑ k', a k' * E (t k') := by simp [hδ]
    _ = ∑ j, E (X.T j) * ∑ k', a k' * X.D j (t k') := by
        simp_rw [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hl]

theorem extend_derivation_family {K : Type} [Field K] {s b : ℕ} (c : Fin b → Fin s → K) (hc : LinearIndependent K c) :
    ∃ e : Fin b → Fin s, (Matrix.of fun a k => c k (e a)).det ≠ 0 := by
  classical
  let N : Matrix (Fin s) (Fin b) K := Matrix.of fun l k => c k l
  have hrank : N.transpose.rank = b := by
    have hT : N.transpose.row = c := by ext k l; rfl
    rw [Matrix.rank_eq_finrank_span_row, hT, finrank_span_eq_card hc]
    simp
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrank
  have htop : Submodule.span K (Set.range N.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank]; simp)
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' K N.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [hlo_136, htop])
  have hcard : Fintype.card κ = b := by
    rw [← Module.finrank_eq_card_basis B]
    simp
  let e' : Fin b ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e', fun h0 => ?_⟩
  have hrows : LinearIndependent K (Matrix.of fun i k => c k ((a ∘ e') i)).row :=
    (hli.comp e' e'.injective)
  exact (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit).1 hrows) |>.ne_zero h0

theorem exists_nonzero_row_pairing {s b : ℕ} (V : Fin s → Fin b → ℚ) (e : Fin b → Fin s)
    (he : (Matrix.of fun a k => V (e a) k).det ≠ 0) (h : Fin b → ℚ) (hh : h ≠ 0) :
    ∃ l, ∑ k, h k * V l k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hh
  refine Matrix.eq_zero_of_mulVec_eq_zero he (funext fun a => ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hc (e a)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aeval_aeval_int {σ ι : Type} (φ : σ → MvPolynomial ι ℚ) (x : ι → ℚ) (Q : MvPolynomial σ ℤ) :
    aeval x (aeval φ Q) = aeval (fun o => aeval x (φ o)) Q :=
  MvPolynomial.comp_aeval_apply φ ((aeval x : MvPolynomial ι ℚ →ₐ[ℚ] ℚ).restrictScalars ℤ) Q

theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {v : σ → F}
    (h : bounded_field_coordinates e R v) (he : e ≤ e') (hR : R ≤ R') : bounded_field_coordinates e' R' v := by
  obtain ⟨H, hH, hd, hc, exi_115⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, exi_115⟩

end algebraic_bound_lifting

open algebraic_bound_lifting in
theorem algebraic_bound_lifting_holds : algebraic_bound_lifting := by
  intro h_loc_6143 h_arg_12540 G G' hL h_loc_18029 uniform_number_field_tuple_estimate h_mem_1411 X g b t r J h_arg_11099 hti hsize hrel
  classical
  have hG : Num_100 G := hL.1
  obtain ⟨h_loc_10313, h_loc_20086, h_le_1859, h_loc_8050⟩ := h_arg_11099
  obtain ⟨_, h_loc_22492, _, _, _, _, h_loc_22093, h_loc_1631, _⟩ := h_loc_18029
  set L := G^[3] g with h_loc_21268
  have h_mem_2490 : g ≤ L := hG.le_iterate_of_growth 3 g
  have h_loc_23519 : G L ≤ G' g := hL.le (i := 4) (Function.iterate_succ_apply' G 3 g).symm.le (by norm_num)
  have blo_104 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans h_le_1859.1
  have h_loc_11767 : (G L : ℝ) ≤ G' g := by exact_mod_cast h_loc_23519
  have h_loc_20776 : X.ArithmeticScaleConditions L (G L) J := by
    refine ⟨⟨h_loc_10313.indep, h_loc_10313.base, h_loc_10313.top, h_loc_10313.card_le.trans h_mem_2490,
      ⟨fun j => alg_111 (h_loc_10313.size.1 j) h_mem_2490, fun l => alg_111 (h_loc_10313.size.2.1 l) h_mem_2490,
        fun i => alg_111 (h_loc_10313.size.2.2 i) h_mem_2490⟩⟩,
      ⟨fun l => (h_loc_20086.1 l).trans ?_, fun i => (h_loc_20086.2 i).trans ?_⟩,
      ⟨h_loc_11767.trans h_le_1859.1, fun k => (mul_le_mul_of_nonneg_right h_loc_11767 (ht_nonneg_of_number_field _)).trans (h_le_1859.2 k)⟩,
      fun f hf => h_loc_8050 f (alg_111 hf h_loc_23519)⟩ <;>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_2490) blo_104
  have hmem : ∀ f, Alg_102 L X.y f → f ∈ X.z.A := fun f hf => h_loc_20776.2.2.2 f (alg_111 hf (hG.weight_lt_of_boundary_bound L).le)
  have eva_108 : ∀ f, Alg_102 L X.y f → f ≠ 0 → X.z.val f ≠ 0 := fun f hf h0 => ((uniform_number_field_tuple_estimate X L J).2 h_loc_20776 f hf).1 h0
  let E : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, h_loc_10313.indep⟩
  have hcard := h_loc_10313.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_le_422 : g + 2 ≤ G g := hG.add_two_le_majorant_1 g
  have h_le_5331 : 2 * G g ≤ G^[2] g := by
    have := hG.lev_100 (i := 1) (b := g) (x := G g) (y := G g) le_rfl le_rfl
    rw [two_mul]; exact this
  have h_loc_1476 : ∀ l a, X.D l (X.c (X.j a)) = 0 := fun l a => X.vertical l _ (by
    rw [h_loc_10313.base]; exact IntermediateField.subset_adjoin _ _ ⟨X.j a, rfl⟩)
  have map_product_le_add_degree_1 : ∀ l, E.Inv_100 (g + 2) (fun i => X.D l (E.y i)) := fun l => by
    refine ⟨by simp [E]; omega, by simp [E]; omega, fun i => ?_⟩
    rcases i with a | i
    · change Alg_102 (g + 2) X.y (X.D l (X.c (X.j a)))
      rw [h_loc_1476]
      exact alg_111 (by simpa using alg_of_size_int_cast_1 X.y 0 (by norm_num)) (by omega)
    · change Alg_102 (g + 2) X.y (X.D l (X.T i))
      rw [X.dual]
      split_ifs
      · exact alg_111 (by simpa using alg_of_size_int_cast_1 X.y 1 (by norm_num)) (by omega)
      · exact alg_111 (by simpa using alg_of_size_int_cast_1 X.y 0 (by norm_num)) (by omega)
  have h_loc_9617 : ∀ l k, Alg_102 (G (g + 2)) X.y (X.D l (t k)) := fun l k =>
    h_loc_1631 E (g + 2) (X.D l) (t k) (map_product_le_add_degree_1 l) (alg_111 (hsize k) (by omega))
  have h_loc_24388 : ∀ l k, Alg_102 L X.y (X.D l (t k)) := fun l k =>
    alg_111 (h_loc_9617 l k) (hG.up (hG.apply_le_iterate_succ (i := 1) h_le_422) (by norm_num))
  have hli := independent_derivatives_of_algebraic_independence h_loc_6143 h_arg_12540 X.toFieldWithFinitelyGeneratedSubfield t hti
  have hbs : b ≤ X.s := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e, he⟩ := extend_derivation_family _ hli
  let orbit_approximation : Fin X.s → Fin b → ℚ := fun l k => X.z.val (X.D l (t k))
  have hV : (Matrix.of fun a k => orbit_approximation (e a) k).det ≠ 0 := by
    have log_height_le_of_size_bound : Alg_102 (G (G (g + 2))) X.y (Matrix.of fun a k => X.D (e a) (t k)).det :=
      (h_loc_22492 E (G (g + 2)) (Fin b)).2 _ (by simp; have := hG.weight_lt_of_boundary_bound (g + 2); omega) fun a k => h_loc_9617 _ _
    have := eva_108 _ (alg_111 log_height_le_of_size_bound (hG.apply_le_iterate_succ (i := 2) (hG.apply_le_iterate_succ (i := 1) h_le_422))) he
    rw [det_mem_and_map_1 X.z (Matrix.of fun a k => X.D (e a) (t k)) fun a k => hmem _ (h_loc_24388 _ _)] at this
    simpa [orbit_approximation] using this
  let x : Fin b ⊕ Fin X.s → ℚ := Sum.elim (fun k => X.z.val (t k)) (fun i => X.z.val (X.T i))
  let valuation_test_family : Finset (Fin b ⊕ Fin X.s) := Finset.univ.map Function.Embedding.inl
  let eT : Fin b → valuation_test_family := fun k => ⟨Sum.inl k, by simp [valuation_test_family]⟩
  have h_loc_6344 : Function.Bijective eT := by
    refine ⟨fun k k' h => by simpa [eT] using h, fun u => ?_⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 u.2
    exact ⟨k, Subtype.ext hk⟩
  have hTcard : valuation_test_family.card ≤ g := by simp [valuation_test_family]; omega
  obtain ⟨H₀, h_loc_107, exists_weighted_homogeneous_monic_relation, h_loc_16179, exi_115⟩ := bounded_coordinates_of_surjective eT h_loc_6344.1 (fun u : valuation_test_family => x u) hrel
  obtain ⟨ℓ, hℓ, h0, eventually_eq_of_equal_invariants, hj0⟩ := exists_vanishing_iterated_partial (fun u : valuation_test_family => x u) g H₀ exists_weighted_homogeneous_monic_relation h_loc_107 exi_115
  set Q := ℓ.foldr (fun i P => pderiv i P) H₀ with hQ
  have weierstrass_root_parameters : (fun k => eval (fun u : valuation_test_family => x u) (pderiv (eT k) Q)) ≠ 0 := fun hz => by
    obtain ⟨k, hk⟩ := h_loc_6344.2 eventually_eq_of_equal_invariants
    exact hj0 (by rw [← hk]; exact congrFun hz k)
  obtain ⟨l, hl⟩ := exists_nonzero_row_pairing orbit_approximation e hV _ weierstrass_root_parameters
  choose P hPb hP0 hP1 using fun k => h_loc_22093 E g (t k) (hsize k)
  let matrix_exponent_weight : Fin b → Option (Fin X.m ⊕ Fin X.s) → X.K := fun k o => o.elim (t k) X.y
  have hyA : ∀ k o, matrix_exponent_weight k o ∈ X.z.A := fun k o => by
    rcases o with _ | a | i
    · exact hmem _ (alg_111 (hsize k) h_mem_2490)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  have hyS : ∀ k o, Alg_102 (2 * G g) X.y (matrix_exponent_weight k o) := fun k o => by
    rcases o with _ | i
    · exact alg_111 (hsize k) (by omega)
    · exact alg_111 (alg_106 X.y i) (by omega)
  have h_le_13 : ∀ k o, Alg_102 L X.y (aeval (matrix_exponent_weight k) (pderiv o (P k))) := fun k o => by
    have hb1 : Bounded_1 (2 * G g) (1 : MvPolynomial (Option (Fin X.m ⊕ Fin X.s)) ℤ) := by
      rw [← C_1]; exact bombieri_lang_height_conjecture_1.bounded_int_const (by simpa using Nat.one_le_two_pow)
    have := (h_loc_22492 E (2 * G g) (Option (Fin X.m ⊕ Fin X.s))).1 (matrix_exponent_weight k) (aeval (matrix_exponent_weight k) (pderiv o (P k))) (hyS k)
      ⟨pderiv o (P k), 1, bombieri_lang_height_conjecture_1.bounded_pderiv_3 (hPb k) o, hb1, by simp, by simp⟩
    exact alg_111 this (hG.apply_le_iterate_succ (i := 2) h_le_5331)
  let π := Fin X.m ⊕ H₀.support
  let p : π → ℚ := Sum.elim (fun a => X.z.val (X.c (X.j a))) (fun m => H₀.coeff m.1)
  let f : Fin b → Option (Fin X.m ⊕ Fin X.s) → π ⊕ (Fin b ⊕ Fin X.s) := fun k o =>
    o.elim (Sum.inr (Sum.inl k)) (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inr i)))
  let ρ : Fin b ⊕ Fin X.s → MvPolynomial (π ⊕ (Fin b ⊕ Fin X.s)) ℤ := Sum.elim (fun k => rename (f k) (P k))
    (fun i => if i = l then w_arith.Variants_1.residue_model_polynomial_vector_condition.Core.uniform_degree_of_weight_cutout_and_lift.universal_support_polynomial (Fin X.m) H₀ ℓ else 0)
  let T' : Finset (Fin b ⊕ Fin X.s) := (Finset.univ.erase l).map Function.Embedding.inr
  have hT' : ∀ i, i ≠ l → Sum.inr i ∈ T' := fun i hi =>
    Finset.mem_map.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  have h_loc_10109 : ∀ k, subst p (ρ (Sum.inl k)) =
      aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (P k) :=
    fun k => by simp only [ρ, subst, Sum.elim_inl, aeval_rename]; rfl
  have hxk : ∀ k, (fun o => aeval x (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) =
      X.z.val ∘ matrix_exponent_weight k := fun k => by
    funext o
    rcases o with _ | a | i <;> simp [f, p, x, matrix_exponent_weight, AnalyticLocalSection.y]
  have h_loc_11251 : subst p (ρ (Sum.inr l)) = rename Subtype.val Q := by
    simp only [ρ, Sum.elim_inr, ite_true]
    exact w_arith.Variants_1.residue_model_polynomial_vector_condition.Core.uniform_degree_of_weight_cutout_and_lift.eval_encoded_polynomial_eq_rename H₀ ℓ _
  have h_le_3726 : ∀ k, aeval (matrix_exponent_weight k) (P k) = 0 := hP0
  have h_ne_zero_1213 : ∀ k, aeval (matrix_exponent_weight k) (pderiv none (P k)) ≠ 0 := hP1
  have h_loc_13801 : polynomial_coordinate_family_condition T' (fun i => subst p (ρ i)) x := by
    refine ⟨fun i hi => ?_, fun v height_cons_one_le_sum wed_100 => ?_⟩
    · rcases i with k | i
      · dsimp only
        rw [h_loc_10109 k, aeval_aeval_int, hxk k, ← (specialize_mv_polynomial X.z _ (hyA k) _).2, h_le_3726 k, place_val_zero]
      · have intermediate_valuation_condition_holds_2 : i = l := by
          by_contra h
          exact hi (hT' i h)
        dsimp only
        rw [intermediate_valuation_condition_holds_2, h_loc_11251, aeval_rename]
        exact h0
    · have h_loc_4643 : ∀ k, v (Sum.inl k) = v (Sum.inr l) * orbit_approximation l k := fun k => by
        have h1 := wed_100 (Sum.inl k) (by simp [T'])
        dsimp only at h1
        rw [h_loc_10109 k, polynomial_substitution_chain_rule] at h1
        have hA : ∀ o, aeval x (aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (pderiv o (P k))) = X.z.val (aeval (matrix_exponent_weight k) (pderiv o (P k))) :=
          fun o => by rw [aeval_aeval_int, hxk k, (specialize_mv_polynomial X.z _ (hyA k) _).2]
        have hW : ∀ o, ∑ u, v u * aeval x (pderiv u (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) = o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) :=
          fun o => by
            rcases o with _ | a | i
            · exact sum_pderiv_variable x v (Sum.inl k)
            · show ∑ u, v u * aeval x (pderiv u (C (p (Sum.inl a)))) = 0
              simp
            · exact sum_pderiv_variable x v (Sum.inr i)
        simp_rw [hA, hW] at h1
        have hD := derivation_mv_polynomial_aeval ((X.D l).restrictScalars ℤ) (matrix_exponent_weight k) (P k)
        rw [h_le_3726 k, map_zero] at hD
        have h_loc_5200 : ∀ o, ((X.D l).restrictScalars ℤ) (matrix_exponent_weight k o) ∈ X.z.A := fun o => by
          rcases o with _ | a | i
          · exact hmem _ (h_loc_24388 l k)
          · show X.D l (X.c (X.j a)) ∈ X.z.A
            rw [h_loc_1476]; exact zero_mem _
          · show X.D l (X.T i) ∈ X.z.A
            rw [X.dual]; split_ifs
            · exact one_mem _
            · exact zero_mem _
        have hU := congrArg X.z.val hD
        rw [place_val_zero, valuation_sum_mul X.z _ _ (fun o => (specialize_mv_polynomial X.z _ (hyA k) _).1) h_loc_5200] at hU
        have hUo : ∀ o, X.z.val (((X.D l).restrictScalars ℤ) (matrix_exponent_weight k o)) =
            o.elim (orbit_approximation l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0) := fun o => by
          rcases o with _ | a | i
          · rfl
          · show X.z.val (X.D l (X.c (X.j a))) = 0
            rw [h_loc_1476, place_val_zero]
          · show X.z.val (X.D l (X.T i)) = if l = i then 1 else 0
            rw [X.dual]; split_ifs
            · exact val_100 X.z
            · exact place_val_zero X.z
        simp_rw [hUo] at hU
        set c := v (Sum.inr l)
        have h_loc_22623 : ∑ o, X.z.val (aeval (matrix_exponent_weight k) (pderiv o (P k))) *
            (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * o.elim (orbit_approximation l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) = 0 := by
          have : ∀ o, X.z.val (aeval (matrix_exponent_weight k) (pderiv o (P k))) *
              (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
                c * o.elim (orbit_approximation l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) =
              X.z.val (aeval (matrix_exponent_weight k) (pderiv o (P k))) *
                o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * (X.z.val (aeval (matrix_exponent_weight k) (pderiv o (P k))) *
                o.elim (orbit_approximation l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) := fun o => by ring
          rw [Finset.sum_congr rfl fun o _ => this o, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hU]
          ring
        rw [Fintype.sum_option, Fintype.sum_sum_type] at h_loc_22623
        have hz2 : ∀ i, X.z.val (aeval (matrix_exponent_weight k) (pderiv (some (Sum.inr i)) (P k))) *
            (v (Sum.inr i) - c * (if l = i then 1 else 0)) = 0 := fun i => by
          by_cases hi : l = i
          · rw [ite_eq_left_iff.2 (fun h => absurd hi h) , ← hi]; ring
          · rw [ite_eq_right_iff.2 (fun h => absurd h hi), height_cons_one_le_sum _ (hT' i (Ne.symm hi))]; ring
        simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, sub_zero, mul_zero,
          Finset.sum_const_zero, hz2, add_zero] at h_loc_22623
        have hAn := eva_108 _ (h_le_13 k none) (h_ne_zero_1213 k)
        rw [(specialize_mv_polynomial X.z _ (hyA k) _).2] at hAn
        rw [(specialize_mv_polynomial X.z _ (hyA k) _).2] at h_loc_22623
        have := (mul_eq_zero.1 h_loc_22623).resolve_left hAn
        linarith
      have h2 := wed_100 (Sum.inr l) (by simp [T'])
      dsimp only at h2
      have h_loc_25116 : ∀ R : MvPolynomial valuation_test_family ℚ, rename Subtype.val R =
          aeval (fun u : valuation_test_family => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) R := fun R => by
        rw [← aeval_X_left_apply (rename Subtype.val R), aeval_rename]; rfl
      rw [h_loc_11251, h_loc_25116, polynomial_substitution_chain_rule] at h2
      simp_rw [sum_pderiv_variable] at h2
      have hB : ∀ u' : valuation_test_family, aeval x (aeval (fun u : valuation_test_family => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ))
          (pderiv u' Q)) = eval (fun u : valuation_test_family => x u) (pderiv u' Q) := fun u' => by
        rw [← h_loc_25116, aeval_rename]
        rfl
      simp_rw [hB] at h2
      rw [← Fintype.sum_bijective eT h_loc_6344 (fun k => eval (fun u : valuation_test_family => x u) (pderiv (eT k) Q) * v (Sum.inl k))
        (fun u' : valuation_test_family => eval (fun u : valuation_test_family => x u) (pderiv u' Q) * v u'.1) (fun k => rfl)] at h2
      simp_rw [h_loc_4643] at h2
      have h3 : v (Sum.inr l) * ∑ k, eval (fun u : valuation_test_family => x u) (pderiv (eT k) Q) * orbit_approximation l k = 0 := by
        rw [Finset.mul_sum, ← h2]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h_ne_zero_17 : v (Sum.inr l) = 0 := (mul_eq_zero.1 h3).resolve_right hl
      funext u
      rcases u with k | i
      · rw [h_loc_4643, h_ne_zero_17, zero_mul]; rfl
      · by_cases hi : i = l
        · rw [hi, h_ne_zero_17]; rfl
        · exact height_cons_one_le_sum _ (hT' i hi)
  have h_le_2496 : G g ≤ L := hG.up (i := 1) (j := 3) (b := g) (x := G g) le_rfl (by norm_num)
  have hgg : g + g ≤ G g := hG.lev_100 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
  have hL2 : b + X.s ≤ L := by omega
  have hN : (g + 1) ^ g ≤ G^[2] g :=
    hG.pow_le_span_bounded_monomials (i := 1) (le_trans (Nat.le_succ _) h_le_422 : g + 1 ≤ G g) (hG.le_iterate_of_growth 1 g)
  have hNN : (g + 1) ^ g * (g + 1) ^ g ≤ L := hG.mat_101 (i := 2) hN hN
  have hbound : ∀ i, Bounded_1 L (ρ i) := by
    intro i
    rcases i with k | i
    · exact bombieri_lang_height_conjecture_1.effective_form_bound_mono h_le_2496 (bombieri_lang_height_conjecture_1.bounded_rename_of_le (hPb k) (f k))
    · show Bounded_1 L (if i = l then _ else 0)
      split_ifs
      · obtain ⟨h1, h2⟩ := w_arith.Variants_1.residue_model_polynomial_vector_condition.Core.uniform_degree_of_weight_cutout_and_lift.encoded_polynomial_degree_and_size (γ := Fin X.m) ℓ exists_weighted_homogeneous_monic_relation hTcard hℓ
        exact ⟨h1.trans (by omega), h2.trans (hNN.trans Nat.lt_two_pow_self.le)⟩
      · exact bombieri_lang_height_conjecture_1.bounded_zero_1 L
  have h_loc_22333 := h_mem_1411 L ℚ π (Fin b ⊕ Fin X.s) p T' ρ x (by simp; omega) hbound h_loc_13801 (Sum.inr l)
  let φ : Option T' → Fin X.s := fun o => o.elim l fun u => u.1.elim (fun _ => l) id
  have h_loc_4576 : ∀ u : T', ∃ i, i ≠ l ∧ u.1 = Sum.inr i := fun u => by
    obtain ⟨i, hi, hu⟩ := Finset.mem_map.1 u.2
    exact ⟨i, (Finset.mem_erase.1 hi).1, hu.symm⟩
  have hφ : Function.Injective φ := by
    intro o o' h
    rcases o with _ | u <;> rcases o' with _ | u'
    · rfl
    · obtain ⟨i', hi', hu'⟩ := h_loc_4576 u'
      simp only [φ, Option.elim, hu', Sum.elim_inr, id] at h
      exact absurd h.symm hi'
    · obtain ⟨i, hi, hu⟩ := h_loc_4576 u
      simp only [φ, Option.elim, hu, Sum.elim_inr, id] at h
      exact absurd h hi
    · obtain ⟨i, hi, hu⟩ := h_loc_4576 u
      obtain ⟨i', hi', hu'⟩ := h_loc_4576 u'
      simp only [φ, Option.elim, hu, hu', Sum.elim_inr, id] at h
      exact congrArg some (Subtype.ext (by rw [hu, hu', h]))
  have hcomp : (X.z.val ∘ X.T) ∘ φ = fun o : Option T' => o.elim (x (Sum.inr l)) fun u => x u := by
    funext o
    rcases o with _ | u
    · rfl
    · obtain ⟨i, hi, hu⟩ := h_loc_4576 u
      simp [φ, hu, x]
  have h_le_4222 := bounded_coordinates_of_surjective φ hφ (X.z.val ∘ X.T) (by rw [hcomp]; exact h_loc_22333)
  refine arithmetic_tuple_bound_mono h_le_4222 h_loc_23519 ?_
  set S := ∑ k, ht (X.z.val (X.c k)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => ht_nonneg_of_number_field _
  have hr0 : 0 ≤ r := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h_loc_107)
    exact (ht_nonneg_of_number_field _).trans (h_loc_16179 α)
  have h_loc_17797 : ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) ≤ g * S := by
    calc _ ≤ ∑ _a : Fin X.m, S := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun k => ht (X.z.val (X.c k))) (fun k _ => ht_nonneg_of_number_field _)
            (Finset.mem_univ (X.j a))
      _ = X.m * S := by simp
      _ ≤ g * S := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : X.m ≤ g)) hS0
  have h_loc_4651 : ∑ m : H₀.support, ht (H₀.coeff m.1) ≤ ((g + 1) ^ g : ℕ) * r := by
    calc _ ≤ ∑ _m : H₀.support, r := Finset.sum_le_sum fun m _ => h_loc_16179 m.1
      _ = H₀.support.card * r := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast w_arith.Variants_1.residue_model_polynomial_vector_condition.Core.uniform_degree_of_weight_cutout_and_lift.card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation hTcard) hr0
  have h_mem_1249 : ∑ k, ht (p k) =
      ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) + ∑ m : H₀.support, ht (H₀.coeff m.1) :=
    Fintype.sum_sum_type _
  set N := (g + 1) ^ g with h_loc_22791
  have hC : G L * (1 + g + N) ≤ G' g := by
    have h4 : G L ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).symm.le
    have h_loc_19801 : 1 + g ≤ G^[2] g := hG.up (i := 1) (j := 2) (b := g) (x := 1 + g) (by show 1 + g ≤ G g; omega) (by norm_num)
    have h3 : 1 + g + N ≤ G^[4] g := hG.up (hG.lev_100 (i := 2) h_loc_19801 hN) (by norm_num)
    exact hL.le (hG.mat_101 (i := 4) h4 h3) (by norm_num)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (G L : ℝ) * (1 + ∑ k, ht (p k)) ≤ G L * ((1 + g + N) * (1 + r + S)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [h_mem_1249]
        nlinarith [mul_nonneg hg0 hr0, mul_nonneg lie_103 hS0, mul_nonneg hg0 hS0, mul_nonneg lie_103 hr0]
    _ = ((G L * (1 + g + N) : ℕ) : ℝ) * (1 + r + S) := by push_cast; ring
    _ ≤ G' g * (1 + r + S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

end w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
