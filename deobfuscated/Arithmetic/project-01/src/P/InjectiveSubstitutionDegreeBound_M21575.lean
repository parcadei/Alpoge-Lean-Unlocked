import P.RegularRelationOfPderivNeZero_M43866

namespace NumberFieldPolynomials_6

open NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

open private inl_mem_range_sum_map_iff inr_mem_range_sum_map_iff presentation_tangent_zero presentation_tangent_smul from P.InrMemRangeSumMapIff_M51076
open private regular_relation_of_pderiv_ne_zero from P.RegularRelationOfPderivNeZero_M43866

def pad_100 (F : Type) [Field F] [NumberField F] (e : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, projective_point_field_condition β n (ρ i)) →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ projective_point_field_condition (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, fib_104 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, fib_104 β x b + t n

variable {e : ℕ → ℕ} {t : ℕ → ℝ} {τ : ℝ} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem inj_100 (h : pad_100 F e t) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, projective_point_field_condition β n (ρ l)) {x : ι → F} (hx : Isn_100 f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ projective_point_field_condition (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, Dua_100 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => min_115 v I.1) ≤ ∑ s, fib_104 β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, fib_104 β x b + t n := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      finsum_over_fiber_eq_base_add_ite x (w ∘ E.symm) (ρ l) := fun w l => (fiber_eval_rename E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have dif_105 : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, h_loc_8730⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← h_loc_8730]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 dif_105.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, fib_104 (β ∘ E) (x ∘ E) b ≤ fib_104 β x b := fun b =>
    log_108 fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => mul_108 id (fun l => by simp) E.symm.injective (hρ i i.2)) (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) dif_105 (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine log_108 fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

variable {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι}
  {R : ι → MvPolynomial (Z ⊕ ι) ℤ} {z : Z → F}

theorem pro_106 (h : pad_100 F e t) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, projective_point_field_condition (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b))
    (hz : Isn_100 a G z) {x : Fin r → ι → F} (hx : ∀ j, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (exists_nearby_value_with_bounded_finset (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (min_115 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) + t n := by
  classical
  have hβ : (bal_100 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = bal_100 := by ext1 (s | s) <;> rfl
  refine (inj_100 (n := n) h bal_100 (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (presentation_tangent_zero hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact mul_108 (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt inl_mem_range_sum_map_iff.2 hl))
    · exact mul_108 (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inr_mem_range_sum_map_iff.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_partial_specialization, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, wed_100, hI⟩
    obtain ⟨h1, h2⟩ := presentation_tangent_smul hz hx wed_100
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact log_108 fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [min_115, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have exi_122 : fib_104 bal_100 (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        log_108 (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have evr_100 : ∀ j, fib_104 bal_100 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        log_108 (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => exi_122).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => evr_100 j).trans_eq (by simp)
      · exact evr_100 j

private theorem ind_101 (h : pad_100 F e t) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (min_115 v))
    {T : ℕ} (hd : point_set_condition r T f P) (hτ : ∀ m < T, t m ≤ τ) (k : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < k → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b)) → (∀ i ∉ A, projective_point_field_condition (fun _ => ()) n (G i)) →
      Isn_100 (Subtype.val : A → Z) G z → (con_101 e)^[k] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ := by
  classical
  induction k with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ k ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : con_101 e n ≤ T := (iterate_lift_ge e k _).trans hT
  have hs : n ≤ con_101 e n := iterate_lift_ge e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H ∧ exists_nearby_value_with_bounded_finset (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_loc_8439⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_nonzero_vanishing_polynomial h0
      (by simpa using mul_108 (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_loc_8439
    obtain ⟨G', h4, h5, s, abv_100⟩ := exists_vanishing_polynomial_regular h1 h2 h3
    refine ih (con_101 e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => projective_point_field_condition_mono_1 (hR b hb) hs) (fun i hi => ?_) (regular_relation_of_pderiv_ne_zero hz h5 abv_100) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact mul_108 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (projective_point_field_condition_mono_1 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact projective_point_field_condition_mono_1 (hG i (by simpa [his] using hi)) hs
  have h_le_1240 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := exists_finset_bounded_polynomials_2 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_le_1240 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, eva_108⟩ := hd ((S.filter fun H => H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H).image (exists_nearby_value_with_bounded_finset (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (specialization_total_degree_le_1 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, block_polynomial_condition.exists_nearby_value_with_bounded_finset _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_loc_8439⟩ | ⟨v, wed_100, hI⟩ := pro_106 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_loc_8439 (eva_108 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (min_115 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (wed_100 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [hτ n (lt_of_lt_of_le (by unfold con_101; omega) hT'),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_le_1240) h3]

theorem nonsingular_coordinate_point_bound (h : pad_100 F e t) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (min_115 v))
    (hd : point_set_condition r (bound e n) f P) (hτ : ∀ m < bound e n, t m ≤ τ) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ :=
  ind_101 h hf hμ hP hd hτ (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end NumberFieldPolynomials_6
