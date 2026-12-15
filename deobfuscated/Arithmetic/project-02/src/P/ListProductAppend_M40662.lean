import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open _root_.w_arith.PolynomialLinearAlgebra_1.Order _root_.w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

private theorem perm_eq_one_of_card_orbits {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) = k) : τ = 1 := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ⟨v, Finset.mem_univ _, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega)
  exact Equiv.ext fun v => (hinj (Finset.mem_univ (τ v)) (Finset.mem_univ v)
    (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl))).trans (Perm.one_apply v).symm

private theorem exists_swap_of_card_orbits_add_one {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) + 1 = k) : ∃ p q, p ≠ q ∧ τ = swap p q := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p := by
    by_contra eva_108
    push Not at eva_108
    have hbij : Function.Bijective (Quot.mk (fun v w : Fin k => τ v = w)) := by
      refine ⟨fun v w hvw => ?_, Quot.mk_surjective⟩
      have hgen := Quot.eqvGen_exact hvw
      clear hvw
      induction hgen with
      | rel x y hxy => rw [← hxy, eva_108]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
    omega
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := Finset.univ.erase p)
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      by_cases wed_100 : v = p
      · subst wed_100
        exact ⟨τ v, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩,
          Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl)⟩
      · exact ⟨v, Finset.mem_erase.2 ⟨wed_100, Finset.mem_univ _⟩, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [← Nat.card_eq_fintype_card]
      omega)
  have hfix : ∀ w, w ≠ p → τ w ≠ p → τ w = w := fun w hw h_loc_8940 =>
    hinj (Finset.mem_erase.2 ⟨h_loc_8940, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
      (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := w) (b := τ w) rfl))
  have hq : τ (τ p) = p := by
    by_contra eva_108
    exact hp (τ.injective (hfix (τ p) hp eva_108))
  refine ⟨p, τ p, hp.symm, Equiv.ext fun w => ?_⟩
  by_cases hw₁ : w = p
  · subst hw₁
    rw [swap_apply_left]
  by_cases hw₂ : w = τ p
  · subst hw₂
    rw [hq, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hw₁ hw₂]
  exact hfix w hw₁ fun h_loc_8940 => hw₂ (τ.injective (h_loc_8940.trans hq.symm))

private theorem finset_word_eq_sorted_word {n : ℕ} (P : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ P) : card_le_of_derivative_lower_bound P = exists_eventual_affine_exponent l := by
  unfold card_le_of_derivative_lower_bound
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    ((List.pairwise_lt_finRange n).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (hl.imp ne_of_lt)]
  intro a
  simp [hm]

private theorem list_product_append {n : ℕ} (l₁ l₂ : List (Fin n)) : exists_eventual_affine_exponent (l₁ ++ l₂) = exists_eventual_affine_exponent l₁ * exists_eventual_affine_exponent l₂ := by
  simp [exists_eventual_affine_exponent]

private theorem product_union_1 {n : ℕ} (P Q : Finset (Fin n)) (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    card_le_of_derivative_lower_bound (P ∪ Q) = card_le_of_derivative_lower_bound P * card_le_of_derivative_lower_bound Q := by
  rw [finset_word_eq_sorted_word (P ∪ Q) ((List.finRange n).filter (· ∈ P) ++ (List.finRange n).filter (· ∈ Q)),
    list_product_append]
  · rfl
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h a ha.2 b hb.2
  · intro i
    simp

private theorem empty_product_eq_one {n : ℕ} : card_le_of_derivative_lower_bound (∅ : Finset (Fin n)) = 1 := by
  exact finset_word_eq_sorted_word ∅ [] List.Pairwise.nil (by simp)

private theorem finset_word_singleton {n : ℕ} (i : Fin n) : card_le_of_derivative_lower_bound {i} = gen i := by
  rw [finset_word_eq_sorted_word {i} [i] (List.pairwise_singleton _ _) (by simp)]
  simp [exists_eventual_affine_exponent]

private def plane_parameter_bounds {k d : ℕ} (u : GaloisEquivariantPlaneData k d) (β : ℂ) (a b h h' : ℝ) : Prop :=
  β.re ∈ Ioo a b ∧ β.im ∈ Ioo h h' ∧ ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t

private theorem period_quadratic_lattice_bound (F : Set ℝ) (hF : F.Finite) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, |y - x| < δ → y = x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hF.sdiff (t := {x})).isClosed.isOpen_compl x (by simp)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra eva_108
  exact hball (by simpa [Real.dist_eq] using hyx) ⟨hy, eva_108⟩

private theorem analytic_order_unique {k d : ℕ} {u : GaloisEquivariantPlaneData k d} {β : ℂ} {m n : ℕ} (hm : u.analytic_order_condition_2 β m)
    (hn : u.analytic_order_condition_2 β n) : m = n := by
  unfold GaloisEquivariantPlaneData.analytic_order_condition_2 at hm hn
  obtain ⟨r, hr1, rea_104⟩ := (hm.and hn).exists
  exact hr1.symm.trans rea_104

private theorem monodromy_eq_one {k d : ℕ} (hC : small_range_local_constancy) (hk : 0 < k) (S : Frame k d) (u : GaloisEquivariantPlaneData k d)
    {a b h : ℝ} (hadm : SmallRangeSequence u a b h) (hme_109 : ∀ T : ℂ, ¬(u.F T).Separable → T.re ∈ Icc a b → h < T.im) :
    S.M u a b h = 1 := by
  obtain ⟨g, hg, hgh⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hreg : ∀ x ∈ Icc a b, ∀ t ≤ h, EquivariantDomainMap u x t := by
    intro x hx t ht
    by_contra hs
    exact absurd (hme_109 ⟨x, t⟩ hs hx) (not_lt.2 ht)
  have h_loc_13090 : SmallRangeSequence u a b g := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx g hgh⟩
  rw [(hC k d S u a b g hk h_loc_13090).2.1 h hgh (fun x hx t ht => hreg x hx t ht.2)]
  exact hg a b h_loc_13090

private theorem exists_polynomial_with_bounded_partial_degrees {k d : ℕ} (u : GaloisEquivariantPlaneData k d) (hfin : {T | ¬(u.F T).Separable}.Finite) (β : ℂ) :
    ∃ a b h h', plane_parameter_bounds u β a b h h' := by
  obtain ⟨δ₁, hδ₁, hg₁⟩ := period_quadratic_lattice_bound (Complex.re '' {T | ¬(u.F T).Separable}) (hfin.image _) β.re
  obtain ⟨δ₂, hδ₂, hg₂⟩ := period_quadratic_lattice_bound (Complex.im '' ({T | ¬(u.F T).Separable} ∩ {T | T.re = β.re}))
    ((hfin.inter_of_left _).image _) β.im
  refine ⟨β.re - δ₁ / 2, β.re + δ₁ / 2, β.im - δ₂ / 2, β.im + δ₂ / 2,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro x hx t ht
  by_contra hs
  have hxr : x = β.re :=
    hg₁ x ⟨⟨x, t⟩, hs, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rcases ht with eva_108 | ⟨ht, htne⟩
  · exact eva_108 hxr
  · exact htne (hg₂ t ⟨⟨x, t⟩, ⟨hs, hxr⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

private theorem equivariant_domain_map_of_mem_interval {k d : ℕ} {u : GaloisEquivariantPlaneData k d} {β : ℂ} {a b h h' : ℝ} (hi : plane_parameter_bounds u β a b h h')
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc h h') (eva_108 : t ≠ β.im) : EquivariantDomainMap u x t :=
  hi.2.2 x hx t (by
    by_cases hxr : x = β.re
    · exact Or.inr ⟨ht, eva_108⟩
    · exact Or.inl hxr)

private theorem vertical_segment_estimate {k d : ℕ} {u : GaloisEquivariantPlaneData k d} {β : ℂ} {a b h h' : ℝ} (hi : plane_parameter_bounds u β a b h h')
    {c c' t : ℝ} (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b) (hcc : c ≤ c') (h_loc_16502 : c ≠ β.re) (h_ne_zero_885 : c' ≠ β.re)
    (ht : t ∈ Icc h h') (eva_108 : t ≠ β.im) : SmallRangeSequence u c c' t :=
  ⟨hcc, fun s => ⟨hi.2.2 c hc s (Or.inl h_loc_16502), hi.2.2 c' hc' s (Or.inl h_ne_zero_885)⟩,
    fun x hx => equivariant_domain_map_of_mem_interval (x := x) hi ⟨hc.1.trans hx.1, hx.2.trans hc'.2⟩ ht eva_108⟩

private theorem rectangle_comparison {k d : ℕ} (hC : small_range_local_constancy) (hk : 0 < k) (S : Frame k d) (u : GaloisEquivariantPlaneData k d)
    {β : ℂ} {a b h h' a' b' g g' : ℝ} (hi : plane_parameter_bounds u β a b h h') (hi' : plane_parameter_bounds u β a' b' g g')
    (ha : a ≤ a') (hb : b' ≤ b) (hh : h ≤ g) (hh' : g' ≤ h') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a' b' g' * (S.M u a' b' g)⁻¹ := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith [hi.1.1, hi.1.2]⟩
  have hB : b ∈ Icc a b := ⟨by linarith [hi.1.1, hi.1.2], le_rfl⟩
  have hA' : a' ∈ Icc a b := ⟨ha, by linarith [hi'.1.1, hi'.1.2]⟩
  have hB' : b' ∈ Icc a b := ⟨by linarith [hi'.1.1, hi'.1.2], hb⟩
  have hg : g ∈ Icc h h' := ⟨hh, by linarith [hi'.2.1.1, hi'.2.1.2]⟩
  have hg' : g' ∈ Icc h h' := ⟨by linarith [hi'.2.1.1, hi'.2.1.2], hh'⟩
  have hv₁ : S.M u a b g = S.M u a b h :=
    (hC k d S u a b h hk (vertical_segment_estimate hi hA hB hA.2 hi.1.1.ne hi.1.2.ne'
      ⟨le_rfl, by linarith [hi.2.1.1, hi.2.1.2]⟩ hi.2.1.1.ne)).2.1 g hh
      (fun x hx t ht => equivariant_domain_map_of_mem_interval hi hx ⟨ht.1, ht.2.trans hg.2⟩ (lt_of_le_of_lt ht.2 hi'.2.1.1).ne)
  have hv₂ : S.M u a b h' = S.M u a b g' :=
    (hC k d S u a b g' hk (vertical_segment_estimate hi hA hB hA.2 hi.1.1.ne hi.1.2.ne' hg'
      hi'.2.1.2.ne')).2.1 h' hh'
      (fun x hx t ht => equivariant_domain_map_of_mem_interval hi hx ⟨hg'.1.trans ht.1, ht.2⟩ (lt_of_lt_of_le hi'.2.1.2 ht.1).ne')
  have hcomp : ∀ t ∈ Icc h h', t ≠ β.im → S.M u a b t = S.M u a' b' t := by
    intro t ht eva_108
    have hab' : a' ≤ b' := by linarith [hi'.1.1, hi'.1.2]
    have e₁ := (hC k d S u a a' t hk (vertical_segment_estimate hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht eva_108)).1 b'
      (vertical_segment_estimate hi hA' hB' hab' hi'.1.1.ne hi'.1.2.ne' ht eva_108)
    have e₂ := (hC k d S u a b' t hk (vertical_segment_estimate hi hA hB' (ha.trans hab') hi.1.1.ne hi'.1.2.ne' ht eva_108)).1 b
      (vertical_segment_estimate hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht eva_108)
    have o₁ : S.M u a a' t = 1 :=
      monodromy_eq_one hC hk S u (vertical_segment_estimate hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht eva_108)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hT.1, hT.2.trans hA'.2⟩ T.im
          (Or.inl (lt_of_le_of_lt hT.2 hi'.1.1).ne)) hs
    have o₂ : S.M u b' b t = 1 :=
      monodromy_eq_one hC hk S u (vertical_segment_estimate hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht eva_108)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hB'.1.trans hT.1, hT.2⟩ T.im
          (Or.inl (lt_of_lt_of_le hi'.1.2 hT.1).ne')) hs
    rw [e₂, e₁, o₁, o₂, one_mul, mul_one]
  rw [hv₂, ← hv₁, hcomp g hg hi'.2.1.1.ne, hcomp g' hg' hi'.2.1.2.ne']

private theorem monodromy_eq_of_isolating_rectangles {k d : ℕ} (hC : small_range_local_constancy) (hk : 0 < k) (S : Frame k d) (u : GaloisEquivariantPlaneData k d)
    {β : ℂ} {a b h h' a₂ b₂ h₂ h₂' : ℝ} (hi₁ : plane_parameter_bounds u β a b h h') (hi₂ : plane_parameter_bounds u β a₂ b₂ h₂ h₂') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a₂ b₂ h₂' * (S.M u a₂ b₂ h₂)⁻¹ := by
  have hi₃ : plane_parameter_bounds u β (max a a₂) (min b b₂) (max h h₂) (min h' h₂') := by
    refine ⟨⟨max_lt hi₁.1.1 hi₂.1.1, lt_min hi₁.1.2 hi₂.1.2⟩, ⟨max_lt hi₁.2.1.1 hi₂.2.1.1,
      lt_min hi₁.2.1.2 hi₂.2.1.2⟩, fun x hx t ht => hi₁.2.2 x ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩ t ?_⟩
    rcases ht with eva_108 | ⟨ht, htne⟩
    · exact Or.inl eva_108
    · exact Or.inr ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, htne⟩
  rw [rectangle_comparison hC hk S u hi₁ hi₃ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
    rectangle_comparison hC hk S u hi₂ hi₃ (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _)]

private theorem monodromy_of_inseparable_fibers {k d : ℕ} (hW : finite_norm_bound_2) (hC : small_range_local_constancy) (hk : 0 < k) (R : OrderedRootData (d + 2))
    (S : Frame k (d + 2)) (u : Num_100 k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (scaled_root_bound : ∀ i, ¬(u.1.F (R.y u.exists_integral_polynomial_simple_root i)).Separable)
    (hε : ∀ i a b h h', plane_parameter_bounds u.1 (R.y u.exists_integral_polynomial_simple_root i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = flat_condition_transpose (ε i))
    (bounded_field_representation_one : ∀ β : ℂ, (∀ i, β ≠ R.y u.exists_integral_polynomial_simple_root i) → ∀ a b h h', plane_parameter_bounds u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b x h : ℝ} (hadm : SmallRangeSequence u.1 a b h) (hx : x ∈ Ioo a b)
    (hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → T.re = x) (v : Fin k) :
    S.M u.1 a b h v = paired_branch_step ε v (card_le_of_derivative_lower_bound (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have h_loc_5689 : ∀ w, paired_branch_step ε w 1 = w := fun w => (hW d (Fin k) ε w).2.1
  have h_loc_22410 : ∀ w g g', paired_branch_step ε w (g * g') = paired_branch_step ε (paired_branch_step ε w g) g' :=
    fun w g g' => (((hW d (Fin k) ε w).2.2.2.2 g).1 g').1
  have h_loc_6035 : ∀ w i, paired_branch_step ε w (gen i) = flat_condition_transpose (ε i) w := fun w i => ((hW d (Fin k) ε w).2.2.2.1 i).1
  have hinj : Function.Injective (R.y u.exists_integral_polynomial_simple_root) := fun i j hij =>
    (R.sorted u.exists_integral_polynomial_simple_root).injective (by simp [hij])
  have hlt : ∀ i j, (R.y u.exists_integral_polynomial_simple_root i).re = (R.y u.exists_integral_polynomial_simple_root j).re → (R.y u.exists_integral_polynomial_simple_root i).im < (R.y u.exists_integral_polynomial_simple_root j).im →
      i < j := fun i j twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at =>
    (R.sorted u.exists_integral_polynomial_simple_root).lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩))
  have hmem : ∀ i (O : Set ℂ), i ∈ R.at u O ↔ R.y u.exists_integral_polynomial_simple_root i ∈ O := fun i O => by simp [OrderedRootData.at]
  have h_loc_12924 : ∀ T : ℂ, EquivariantDomainMap u.1 T.re T.im ↔ (u.1.F T).Separable := fun T => by
    simp only [EquivariantDomainMap, Complex.eta]
  have h_mem_1100 : ∀ i, (R.y u.exists_integral_polynomial_simple_root i).re ∈ Ioo a b → (R.y u.exists_integral_polynomial_simple_root i).re = x :=
    fun i hi => hcol _ (scaled_root_bound i) (Ioo_subset_Icc_self hi)
  suffices H : ∀ n : ℕ, ∀ h : ℝ, SmallRangeSequence u.1 a b h →
      {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.ncard = n →
      ∀ v, S.M u.1 a b h v = paired_branch_step ε v (card_le_of_derivative_lower_bound (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ h hadm rfl v
  intro n
  induction n with
  | zero =>
    intro h hadm hn v
    have h_loc_21902 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.Finite := hfin.subset fun T hT => hT.1
    have hemp := (Set.ncard_eq_zero h_loc_21902).1 hn
    have hnot : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re = x → ¬T.im < h := fun T hT hx' has_fderiv_at_im_of_has_deriv_at => by
      have : T ∈ {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} := ⟨hT, hx', has_fderiv_at_im_of_has_deriv_at⟩
      rw [hemp] at this
      exact this
    have hme_109 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → h < T.im := by
      intro T hT twisted_real_part_cosine_bound
      have hx' := hcol T hT twisted_real_part_cosine_bound
      rcases lt_trichotomy T.im h with hl | he | hg
      · exact absurd hl (hnot T hT hx')
      · have hr := hadm.2.2 T.re twisted_real_part_cosine_bound
        rw [← he, h_loc_12924] at hr
        exact absurd hr hT
      · exact hg
    rw [monodromy_eq_one hC hk S u.1 hadm hme_109]
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [hmem, Finset.notMem_empty, iff_false, mem_ofPred_eq, not_and]
      exact fun hi => hnot _ (scaled_root_bound i) (h_mem_1100 i hi)
    rw [hP, empty_product_eq_one, h_loc_5689]
    rfl
  | succ n ih =>
    intro h hadm hn v
    set C := {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} with h_loc_13171
    have h_loc_21902 : C.Finite := hfin.subset fun T hT => hT.1
    have h_ne_38 : C.Nonempty := by
      rw [← Set.ncard_pos h_loc_21902, hn]
      omega
    obtain ⟨β, h_loc_16956, h_arg_8034⟩ := h_loc_21902.toFinset.exists_max_image Complex.im (by simpa using h_ne_38)
    rw [Set.Finite.mem_toFinset] at h_loc_16956
    have h_le_6937 : ∀ T ∈ C, T.im ≤ β.im := fun T hT => h_arg_8034 T (by simpa using hT)
    obtain ⟨h_loc_19268, h_arg_13456, h_le_8096⟩ := h_loc_16956
    obtain ⟨δ, hδ, weight_difference_bound⟩ := period_quadratic_lattice_bound (Complex.im '' {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x})
      ((hfin.subset fun T hT => hT.1).image _) β.im
    set g := β.im - δ / 2 with hg
    have h_lt_389 : g < β.im := by linarith
    have hbelow : ∀ T ∈ C, T ≠ β → T.im < g := by
      intro T hT eva_108
      by_contra has_independent_restrictions
      push Not at has_independent_restrictions
      have hle := h_le_6937 T hT
      have heq : T.im = β.im := weight_difference_bound _ ⟨T, ⟨hT.1, hT.2.1⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      exact eva_108 (Complex.ext (by rw [hT.2.1, h_arg_13456]) heq)
    have hiso : plane_parameter_bounds u.1 β a b g h := by
      refine ⟨by rw [h_arg_13456]; exact hx, ⟨h_lt_389, h_le_8096⟩, fun x' hx' t ht => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', t⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', t⟩ hs' hx'
      rcases ht with ht | ⟨⟨polynomial_growth_of_matrix_bounds, h_loc_3150⟩, h_loc_24212⟩
      · exact ht (hxx.trans h_arg_13456.symm)
      · rcases h_loc_3150.lt_or_eq with h_loc_3150 | h_loc_3150
        · have h_lt_1099 : (⟨x', t⟩ : ℂ) ∈ C := ⟨hs', hxx, h_loc_3150⟩
          have := hbelow _ h_lt_1099 (fun he => h_loc_24212 (by rw [← he]; rfl))
          exact absurd polynomial_growth_of_matrix_bounds (not_le.2 this)
        · subst h_loc_3150
          exact hs (hadm.2.2 x' hx')
    have h_loc_2945 : SmallRangeSequence u.1 a b g := by
      refine ⟨hadm.1, hadm.2.1, fun x' hx' => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', g⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', g⟩ hs' hx'
      have := weight_difference_bound g ⟨⟨x', g⟩, ⟨hs', hxx⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      linarith
    have h_mem_990 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g} = C \ {β} := by
      ext T
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, h_loc_13171]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, fun he => by rw [he] at h3; linarith⟩
      · rintro ⟨hT, eva_108⟩
        exact ⟨hT.1, hT.2.1, hbelow T hT eva_108⟩
    have hng : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g}.ncard = n := by
      rw [h_mem_990, Set.ncard_sdiff_singleton_of_mem (show β ∈ C from ⟨h_loc_19268, h_arg_13456, h_le_8096⟩), hn]
      simp
    have h_loc_25199 := ih g h_loc_2945 hng
    have h_loc_13404 : S.M u.1 a b h = (S.M u.1 a b h * (S.M u.1 a b g)⁻¹) * S.M u.1 a b g :=
      (inv_mul_cancel_right _ _).symm
    have hsplit : ∀ j, R.y u.exists_integral_polynomial_simple_root j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} ↔
        R.y u.exists_integral_polynomial_simple_root j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < g} ∨ R.y u.exists_integral_polynomial_simple_root j = β := by
      intro j
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩
        by_cases hj : R.y u.exists_integral_polynomial_simple_root j = β
        · exact Or.inr hj
        · exact Or.inl ⟨twisted_real_part_cosine_bound, hbelow _ ⟨scaled_root_bound j, h_mem_1100 j twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ hj⟩
      · rintro (⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ | hj)
        · exact ⟨twisted_real_part_cosine_bound, by linarith⟩
        · rw [hj, h_arg_13456]
          exact ⟨hx, h_le_8096⟩
    by_cases h_arg_5036 : ∃ i, β = R.y u.exists_integral_polynomial_simple_root i
    · obtain ⟨i, hi⟩ := h_arg_5036
      have hτ := hε i a b g h (hi ▸ hiso)
      have h_loc_15897 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
          R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} ∪ {i} := by
        ext j
        rw [Finset.mem_union, Finset.mem_singleton, hmem, hmem, hsplit, hi]
        exact or_congr Iff.rfl hinj.eq_iff
      have h_loc_11950 : ∀ p ∈ R.at u {T | T.re ∈ Ioo a b ∧ T.im < g}, ∀ q ∈ ({i} : Finset (Fin (d + 2))), p < q := by
        intro p hp q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        rw [hmem] at hp
        apply hlt
        · rw [h_mem_1100 p hp.1, ← hi, h_arg_13456]
        · rw [← hi]
          linarith [hp.2]
      rw [h_loc_13404, Perm.mul_apply, hτ, h_loc_25199, h_loc_15897, product_union_1 _ _ h_loc_11950, finset_word_singleton, h_loc_22410, h_loc_6035]
    · push Not at h_arg_5036
      have hτ := bounded_field_representation_one β h_arg_5036 a b g h hiso
      have h_loc_15897 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} := by
        ext j
        rw [hmem, hmem, hsplit]
        exact or_iff_left (fun hj => h_arg_5036 j hj.symm)
      rw [h_loc_13404, hτ, one_mul, h_loc_25199, h_loc_15897]

private theorem inseparable_family_bound {k d : ℕ} (hW : finite_norm_bound_2) (hC : small_range_local_constancy) (hk : 0 < k) (R : OrderedRootData (d + 2))
    (S : Frame k (d + 2)) (u : Num_100 k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (scaled_root_bound : ∀ i, ¬(u.1.F (R.y u.exists_integral_polynomial_simple_root i)).Separable)
    (hε : ∀ i a b h h', plane_parameter_bounds u.1 (R.y u.exists_integral_polynomial_simple_root i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = flat_condition_transpose (ε i))
    (bounded_field_representation_one : ∀ β : ℂ, (∀ i, β ≠ R.y u.exists_integral_polynomial_simple_root i) → ∀ a b h h', plane_parameter_bounds u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b h : ℝ} (hadm : SmallRangeSequence u.1 a b h) (v : Fin k) :
    S.M u.1 a b h v = paired_branch_step ε v (card_le_of_derivative_lower_bound (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have commuting_matrix_polynomial_relation : ∀ T : ℂ, ¬(u.1.F T).Separable → ∀ x t : ℝ, x = T.re → t = T.im → ¬EquivariantDomainMap u.1 x t := by
    rintro T hT x t rfl rfl hr
    exact hT (by simpa [EquivariantDomainMap] using hr)
  have h_loc_15275 : ∀ b : ℝ, {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Finite := fun b =>
    (hfin.image Complex.re).subset (by rintro x ⟨-, T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ b, SmallRangeSequence u.1 a b h →
      {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.ncard = n →
      ∀ v, S.M u.1 a b h v = paired_branch_step ε v (card_le_of_derivative_lower_bound (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ b hadm rfl v
  intro n
  induction n with
  | zero =>
    intro b hadm hn v
    have hempty := (Set.ncard_eq_zero (h_loc_15275 b)).1 hn
    have hnone : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∉ Ioo a b := fun T hT hx =>
      (Set.eq_empty_iff_forall_notMem.1 hempty) T.re ⟨hx, T, hT, rfl⟩
    have hM : S.M u.1 a b h = 1 := by
      apply monodromy_eq_one hC hk S u.1 hadm
      intro T hT hx
      exfalso
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact commuting_matrix_polynomial_relation T hT a T.im h1 rfl (hadm.2.1 T.im).1
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact commuting_matrix_polynomial_relation T hT b T.im h2.symm rfl (hadm.2.1 T.im).2
      exact hnone T hT ⟨h1, h2⟩
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [OrderedRootData.at, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        mem_ofPred_eq]
      exact fun hi => hnone _ (scaled_root_bound i) hi.1
    rw [hM, hP, empty_product_eq_one, (hW d (Fin k) ε v).2.1]
    rfl
  | succ n ih =>
    intro b hadm hn v
    have eva_108 : {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, h_loc_23044, h_arg_1790⟩ := Set.exists_max_image _ id (h_loc_15275 b) eva_108
    have hxab : x ∈ Ioo a b := h_loc_23044.1
    obtain ⟨δ, hδ, weight_difference_bound⟩ := period_quadratic_lattice_bound (Complex.re '' {T | ¬(u.1.F T).Separable}) (hfin.image _) x
    set c := x - min δ (x - a) / 2 with hc
    have hm1 := min_le_left δ (x - a)
    have par_101 := min_le_right δ (x - a)
    have thr_100 : 0 < min δ (x - a) := lt_min hδ (by linarith [hxab.1])
    have hac : a < c := by linarith
    have hcx : c < x := by linarith
    have h_loc_4602 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ≠ c := by
      intro T hT he
      have := weight_difference_bound T.re ⟨T, hT, rfl⟩ (by rw [he, abs_lt]; constructor <;> linarith)
      linarith
    have h_loc_11110 : ∀ t, EquivariantDomainMap u.1 c t := fun t => by
      by_contra hr
      exact h_loc_4602 ⟨c, t⟩ hr rfl
    have hadm₁ : SmallRangeSequence u.1 a c h := ⟨hac.le, fun t => ⟨(hadm.2.1 t).1, h_loc_11110 t⟩,
      fun x' hx' => hadm.2.2 x' ⟨hx'.1, hx'.2.trans (hcx.le.trans hxab.2.le)⟩⟩
    have hadm₂ : SmallRangeSequence u.1 c b h := ⟨(hcx.trans hxab.2).le, fun t => ⟨h_loc_11110 t, (hadm.2.1 t).2⟩,
      fun x' hx' => hadm.2.2 x' ⟨hac.le.trans hx'.1, hx'.2⟩⟩
    have hcomp : S.M u.1 a b h = S.M u.1 c b h * S.M u.1 a c h :=
      (hC k (d + 2) S u.1 a c h hk hadm₁).1 b hadm₂
    have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc c b → T.re = x := by
      intro T hT twisted_real_part_cosine_bound
      have h_le_8851 : T.re ≠ b := fun he => commuting_matrix_polynomial_relation T hT b T.im he.symm rfl (hadm.2.1 T.im).2
      have hle : T.re ≤ x := h_arg_1790 _ ⟨⟨hac.trans_le twisted_real_part_cosine_bound.1, lt_of_le_of_ne twisted_real_part_cosine_bound.2 h_le_8851⟩, T, hT, rfl⟩
      exact weight_difference_bound T.re ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [twisted_real_part_cosine_bound.1])
    have h_loc_4613 : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} =
        {x' | x' ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} \ {x} := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hy, hT⟩
        exact ⟨⟨⟨hy.1, by linarith [hxab.2]⟩, hT⟩, by linarith⟩
      · rintro ⟨⟨hy, T, hT, rfl⟩, eva_108⟩
        refine ⟨⟨hy.1, ?_⟩, T, hT, rfl⟩
        by_contra h_mem_2362
        replace h_mem_2362 := not_lt.1 h_mem_2362
        have hle : T.re ≤ x := h_arg_1790 _ ⟨hy, T, hT, rfl⟩
        exact eva_108 (weight_difference_bound _ ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith))
    have hnc : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'}.ncard = n := by
      rw [h_loc_4613, Set.ncard_sdiff_singleton_of_mem h_loc_23044, hn]
      rfl
    have hsplit : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
        R.at u {T | T.re ∈ Ioo a c ∧ T.im < h} ∪ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h} := by
      ext i
      simp only [OrderedRootData.at, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
        mem_Ioo]
      have eva_108 := h_loc_4602 _ (scaled_root_bound i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_or_gt_of_ne eva_108 with h4 | h4
        · exact Or.inl ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, h2.trans (hcx.trans hxab.2)⟩, h3⟩
        · exact ⟨⟨hac.trans h1, h2⟩, h3⟩
    have hlt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a c ∧ T.im < h}, ∀ q ∈ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h},
        p < q := by
      intro p hp q hq
      simp only [OrderedRootData.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo] at hp hq
      apply (R.sorted u.exists_integral_polynomial_simple_root).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hp.1.2.trans hq.1.1))
    rw [hcomp, Perm.mul_apply, ih c hadm₁ hnc v,
      monodromy_of_inseparable_fibers hW hC hk R S u ε scaled_root_bound hε bounded_field_representation_one hfin hadm₂ ⟨hcx, hxab.2⟩ hcol, hsplit, product_union_1 _ _ hlt,
      (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1]

theorem finite_polynomial_estimate_2 : core_hypothesis := by
  intro hP hPl hC hO k d R S u hk
  have hW : finite_norm_bound_2 := hP.translation_bound_of_steps
  have hU := (hPl k (d + 2) hk).2.2 u.1
  have hfin : {T | ¬(u.1.F T).Separable}.Finite := hU.2.1
  have hsep : ∀ β, (u.1.F β).Separable → u.1.analytic_order_condition_2 β k := hU.2.2.2.1
  have height_bound_prod : monic_of_monic_specializations u.1.2 = ∏ i, (Polynomial.X - Polynomial.C (R.y u.exists_integral_polynomial_simple_root i)) := R.prod u.exists_integral_polynomial_simple_root
  have h_loc_2456 : ∀ i, (monic_of_monic_specializations u.1.2).rootMultiplicity (R.y u.exists_integral_polynomial_simple_root i) = 1 := by
    intro i
    have hr : (monic_of_monic_specializations u.1.2).IsRoot (R.y u.exists_integral_polynomial_simple_root i) := by
      rw [height_bound_prod, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h1 := (Polynomial.rootMultiplicity_pos u.2.2.ne_zero).2 hr
    have h2 := Polynomial.rootMultiplicity_le_one_of_separable u.2.2 (R.y u.exists_integral_polynomial_simple_root i)
    omega
  have h_loc_11944 : ∀ β : ℂ, (∀ i, β ≠ R.y u.exists_integral_polynomial_simple_root i) → (monic_of_monic_specializations u.1.2).rootMultiplicity β = 0 := by
    intro β hβ
    apply Polynomial.rootMultiplicity_eq_zero
    rw [height_bound_prod, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero] using hβ i
  have scaled_root_bound : ∀ i, ¬(u.1.F (R.y u.exists_integral_polynomial_simple_root i)).Separable := by
    intro i hs
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.exists_integral_polynomial_simple_root i)
    have := analytic_order_unique hn (hsep _ hs)
    rw [h_loc_2456 i] at hsum
    omega
  have hnon : ∀ β : ℂ, (∀ i, β ≠ R.y u.exists_integral_polynomial_simple_root i) → u.1.analytic_order_condition_2 β k := by
    intro β hβ
    by_cases hs : (u.1.F β).Separable
    · exact hsep β hs
    · obtain ⟨n, hn, hsum⟩ := u.2.1 β
      rw [h_loc_11944 β hβ] at hsum
      simpa [← hsum] using hn
  have h_loc_19016 : ∀ β a b h h', plane_parameter_bounds u.1 β a b h h' →
      u.1.analytic_order_condition_2 β (Nat.card (Quot fun v w => (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) v = w)) :=
    fun β a b h h' hi => (hO k (d + 2) S u.1 a b h h' β hk hi.1 hi.2.1 hi.2.2).1
  have bounded_field_representation_one : ∀ β : ℂ, (∀ i, β ≠ R.y u.exists_integral_polynomial_simple_root i) → ∀ a b h h', plane_parameter_bounds u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1 := fun β hβ a b h h' hi =>
    perm_eq_one_of_card_orbits _ (analytic_order_unique (h_loc_19016 β a b h h' hi) (hnon β hβ))
  have hlo_102 : ∀ i, ∃ e : Sym2 (Fin k), ¬e.IsDiag ∧ ∀ a b h h', plane_parameter_bounds u.1 (R.y u.exists_integral_polynomial_simple_root i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = flat_condition_transpose e := by
    intro i
    obtain ⟨a, b, h, h', hi⟩ := exists_polynomial_with_bounded_partial_degrees u.1 hfin (R.y u.exists_integral_polynomial_simple_root i)
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.exists_integral_polynomial_simple_root i)
    rw [h_loc_2456 i] at hsum
    have hc := analytic_order_unique (h_loc_19016 _ a b h h' hi) hn
    obtain ⟨p, q, hpq, hτ⟩ :=
      exists_swap_of_card_orbits_add_one (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) (by omega)
    refine ⟨s(p, q), by simpa using hpq, fun a₂ b₂ h₂ h₂' hi₂ => ?_⟩
    rw [← monodromy_eq_of_isolating_rectangles hC hk S u.1 hi hi₂, hτ]
    rfl
  choose ε hdiag hε using hlo_102
  refine ⟨ε, ⟨hdiag, ?_⟩, scaled_root_bound, fun a b h v hadm => inseparable_family_bound hW hC hk R S u ε scaled_root_bound hε bounded_field_representation_one hfin hadm v⟩
  have combine_arithmetic_bounds : ∀ᶠ a : ℝ in atTop, ∀ i, |(R.y u.exists_integral_polynomial_simple_root i).re| < a ∧ (R.y u.exists_integral_polynomial_simple_root i).im < a :=
    eventually_all.2 fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨a, ⟨hadm, hcyc⟩, szp_100⟩ := ((S.top u.1).and combine_arithmetic_bounds).exists
  have hM : ∀ v, S.M u.1 (-a) a a v = paired_branch_step ε v (card_le_of_derivative_lower_bound Finset.univ) := by
    intro v
    rw [inseparable_family_bound hW hC hk R S u ε scaled_root_bound hε bounded_field_representation_one hfin hadm v]
    congr 2
    ext i
    have := szp_100 i
    simp only [OrderedRootData.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo, iff_true]
    exact ⟨abs_lt.1 this.1, this.2⟩
  have ten_101 : ∀ (n : ℕ) v, paired_branch_step ε v (card_le_of_derivative_lower_bound Finset.univ ^ n) = (S.M u.1 (-a) a a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simpa using (hW d (Fin k) ε v).2.1
    | succ n ih =>
      intro v
      rw [pow_succ, (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1, ih, ← hM, pow_succ', Perm.mul_apply]
  intro v w
  obtain ⟨n, -, hn⟩ := (hcyc v w).exists_pow_eq'
  exact ⟨n, by rw [ten_101, hn]⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
