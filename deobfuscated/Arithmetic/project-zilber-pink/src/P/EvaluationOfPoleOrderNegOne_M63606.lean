import Mathlib
import P.WeightedIrreducibilityBounds_M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace LinearApproximation

open Filter Topology Set

lemma card_le_card_mul_of_bounded_fibers {A Q : Type} [Fintype Q] (r : A → Q → Prop) (P : Finset A) (B : ℕ)
    (h : ∀ a ∈ P, ∃ q, r a q) (hB : ∀ q, ∀ P' ⊆ P, (∀ a ∈ P', r a q) → P'.card ≤ B) :
    P.card ≤ Fintype.card Q * B := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun q => P.filter fun a => r a q)
    fun a ha => ?_).trans (Finset.card_biUnion_le_card_mul _ _ _ fun q _ =>
      hB q _ (Finset.filter_subset _ _) fun a ha => (Finset.mem_filter.1 ha).2)
  obtain ⟨q, hq⟩ := h a ha
  exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_filter.2 ⟨ha, hq⟩⟩

lemma ne_zero_of_positive_derivative_at_zeros {G G' : ℝ → ℝ} {b t : ℝ} (hG : ∀ s ∈ Icc 0 b, HasDerivAt G (G' s) s)
    (hpos : ∀ s ∈ Ico 0 b, G s = 0 → 0 < G' s) (h0 : G 0 = 0) (ht : t ∈ Ioo 0 b) : G t ≠ 0 := by
  intro hz
  have h1 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => (0 : ℝ)) (f' := fun _ => 0)
    (a := 0) (b := b) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (B := G) (B' := G')
    h0.ge (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hG s (Ico_subset_Icc_self hs)).hasDerivWithinAt) fun s hs h => hpos s hs h.symm
  have h2 : IsLocalMin G t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hz]; exact h1 hs
  exact (hpos t ⟨ht.1.le, ht.2⟩ hz).ne' (h2.hasDerivAt_eq_zero (hG t (Ioo_subset_Icc_self ht)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma WeightedIrreducibilityBounds.evaluation_of_pole_order_neg_one {f : Mie_100 ι} (h : WeightedIrreducibilityBounds f) : Differentiable ℝ f := (h 1).differentiable (by simp)

lemma has_deriv_at_along_curve (hA : alg_of_size_of_invariant_siegel_quot) {v : ι → Mie_100 ι} {s f : Mie_100 ι} {γ : ℝ → ι → ℝ} {a b t : ℝ}
    (hγ : PeriodUniformization v s γ a b) (ht : t ∈ Icc a b) (hf : Differentiable ℝ f) :
    HasDerivAt (fun t => f (γ t)) (exists_monic_division_degree_bound v f (γ t) / s (γ t)) t := by
  have h1 := (hf (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
  have e : (fun j => v j (γ t) / s (γ t)) = (s (γ t))⁻¹ • fun j => v j (γ t) := by
    ext j; simp [div_eq_inv_mul]
  rw [e, map_smul, ← (hA.1 ι [] 0 0).2.2.2.2.2.1, smul_eq_mul, ← div_eq_inv_mul] at h1
  exact h1

lemma constant_mem_pow (hA : alg_of_size_of_invariant_siegel_quot) (L : List (Mie_100 ι)) (D : ℕ) (c : ℝ) : (fun _ => c : Mie_100 ι) ∈ W L ^ D := by
  simpa using (hA.1 ι L 0 D).2.2.2.2.1 (MvPolynomial.C c) (by simp)

omit [Fintype ι] [DecidableEq ι] in
lemma coordinate_mem_generators (L : List (Mie_100 ι)) (i : ι) : (fun x => x i : Mie_100 ι) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

lemma polynomial_space_vanishing_bound (hA : alg_of_size_of_invariant_siegel_quot) (hE : uniformization_uniqueness_and_boundary_condition) {L : List (Mie_100 ι)} {D B : ℕ} (h2 : 2 ≤ D)
    (h_loc_22687 : ∀ f ∈ W L ^ D, WeightedIrreducibilityBounds f)
    (hK : ∀ (H : ι → Mie_100 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ EquivariantDomainMap H p) → P.card ≤ B)
    {H v : ι → Mie_100 ι} {a j : ι} {g J : Mie_100 ι} {ε : ℝ} (hH : ∀ i, i ≠ a → H i ∈ W L ^ D)
    (wed_100 : ∀ i, WeightedIrreducibilityBounds (v i)) (polynomial_span_condition_holds : v j * v j ∈ W L ^ D) (h_mem_40 : ∀ i, i ≠ a → exists_monic_division_degree_bound v (H i) = 0)
    (h_loc_1609 : ∀ f x, exists_monic_division_degree_bound v f x ≠ 0 → EquivariantDomainMap (Function.update H a f) x) (hg : Differentiable ℝ g)
    (hε : ε ≠ 0) (blo_104 : J ∈ W L ^ D) (h_le_5412 : ∀ z, g z = 0 → J z = ε * exists_monic_division_degree_bound v g z)
    (P : Finset (ι → ℝ))
    (hP : ∀ p ∈ P, (∀ i, i ≠ a → H i p = 0) ∧ g p = 0 ∧ 0 < J p ∧ v j p ≠ 0) : P.card ≤ 3 * B := by
  classical
  have h_loc_17015 := (hA.1 ι [] 0 0).2.2.2.2.2.1
  set R : ℝ := 1 + ∑ p ∈ P, ∑ i, p i * p i with hR
  set h : Fin 3 → Mie_100 ι :=
    ![J, v j * v j, (fun _ => R) - ∑ i, (fun x => x i : Mie_100 ι) * fun x => x i] with hh
  have h3 : ∀ x, h 2 x = R - ∑ i, x i * x i := fun x => by simp [hh]
  have hW : ∀ k, h k ∈ W L ^ D := fun k => by
    fin_cases k
    · exact blo_104
    · exact polynomial_span_condition_holds
    · refine Submodule.sub_mem _ (constant_mem_pow hA L D R) (Submodule.sum_mem _ fun i _ =>
        (hA.1 ι L 0 2).1 D h2 ?_)
      rw [pow_two]
      exact Submodule.mul_mem_mul (coordinate_mem_generators L i) (coordinate_mem_generators L i)
  have hs : exists_monic_division_degree_bound v (fun x => x j) = v j := by
    ext x
    rw [h_loc_17015, (hasFDerivAt_apply j x).fderiv]
    rfl
  have hsq : ∀ x : ι → ℝ, 0 ≤ ∑ i, x i * x i := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨η, hη, hex⟩ := (hE ι v wed_100).2 (Fin 3) h (fun x => x j) P (fun k => h_loc_22687 _ (hW k))
    (fun k => contDiff_apply ℝ ℝ j)
    (isBounded_iff_forall_norm_le.2 ⟨R + 1, fun x hx => by
      have h4 := hx 2
      rw [h3] at h4
      refine (pi_norm_le_iff_of_nonneg (by linarith [hsq x])).2 fun i => ?_
      have h5 := Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]⟩)
    (fun x hx => by rw [hs]; exact mul_self_pos.1 (hx 1))
    fun p hp k => by
      fin_cases k
      · exact (hP p hp).2.2.1
      · exact mul_self_pos.2 (hP p hp).2.2.2
      · show 0 < h 2 p
        rw [h3]
        linarith [Finset.single_le_sum (f := fun p : ι → ℝ => ∑ i, p i * p i) (fun p _ => hsq p) hp]
  rw [hs] at hex
  choose! γ a' b ha hb h0 h_loc_8922 combine_arithmetic_bounds hout using hex
  have hsub : ∀ p ∈ P, ∀ t ∈ Icc 0 (b p), t ∈ Icc (a' p) (b p) := fun p hp t ht =>
    ⟨(ha p hp).le.trans ht.1, ht.2⟩
  have hinj : ∀ p ∈ P, ∀ p' ∈ P, γ p (b p) = γ p' (b p') → b p' ≤ b p → p = p' := by
    intro p hp p' hp' he hle
    have h4 := (hE ι v wed_100).1 (v j) (γ p) (fun t => γ p' (t - (b p - b p'))) (b p - b p') (b p) (wed_100 j)
      (fun t ht => h_loc_8922 p hp t (hsub p hp t ⟨by linarith [ht.1], ht.2⟩))
      (fun t ht => by
        have := h_loc_8922 p' hp' (t - (b p - b p')) (hsub p' hp' _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ⟨this.1, this.2.comp_sub_const t _⟩)
      (by simp only [sub_sub_cancel]; exact he) (by linarith [hb p' hp'])
    simp only [sub_self, h0 p' hp'] at h4
    rcases (sub_nonneg.2 hle).eq_or_lt with h5 | h5
    · rw [← h5, h0 p hp] at h4; exact h4
    · refine absurd ?_ (ne_zero_of_positive_derivative_at_zeros (b := b p) (t := b p - b p')
        (G := fun t => ε * (v j (γ p t) * g (γ p t)))
        (fun s hs => ((has_deriv_at_along_curve hA (h_loc_8922 p hp) (hsub p hp s hs) (wed_100 j).evaluation_of_pole_order_neg_one).mul
          (has_deriv_at_along_curve hA (h_loc_8922 p hp) (hsub p hp s hs) hg)).const_mul ε) (fun s hs hz => ?_) ?_
        ⟨h5, by linarith [hb p' hp']⟩)
      · simp only [h4, (hP p' hp').2.1, mul_zero]
      · have abv_100 := (h_loc_8922 p hp s (hsub p hp s (Ico_subset_Icc_self hs))).1
        have h7 : g (γ p s) = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hε)).resolve_left abv_100
        simp only [h7, mul_zero, zero_add, mul_div_cancel₀ _ abv_100, ← h_le_5412 _ h7]
        exact hη.trans (combine_arithmetic_bounds p hp s ⟨(ha p hp).trans_le hs.1, hs.2⟩ 0)
      · simp only [h0 p hp, (hP p hp).2.1, mul_zero]
  refine card_le_card_mul_of_bounded_fibers (Q := Fin 3) (fun p k => h k (γ p (b p)) = η ∧ exists_monic_division_degree_bound v (h k) (γ p (b p)) ≠ 0) P B
    (fun p hp => hout p hp _ (Or.inr rfl)) fun k P' hP' hk => ?_
  rw [← Finset.card_image_of_injOn (f := fun p => γ p (b p)) fun p hp p' hp' he =>
    (le_total (b p') (b p)).elim (hinj p (hP' hp) p' (hP' hp') he)
      fun hle => (hinj p' (hP' hp') p (hP' hp) he.symm hle).symm]
  refine hK (Function.update H a fun x => h k x - η) _ (fun i => ?_) fun z hz => ?_
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact Submodule.sub_mem _ (hW k) (constant_mem_pow hA L D η)
    · rw [Function.update_of_ne hi]; exact hH i hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
  have hp' := hP' hp
  refine ⟨fun i => ?_, h_loc_1609 _ _ ?_⟩
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact sub_eq_zero.2 (hk p hp).1
    · rw [Function.update_of_ne hi]
      have h4 : ∀ s ∈ Icc 0 (b p), HasDerivAt (fun t => H i (γ p t)) 0 s := fun s hs => by
        simpa only [h_mem_40 i hi, Pi.zero_apply, zero_div] using
          has_deriv_at_along_curve hA (h_loc_8922 p hp') (hsub p hp' s hs) (h_loc_22687 _ (hH i hi)).evaluation_of_pole_order_neg_one
      have h5 := constant_of_has_deriv_right_zero
        (fun s hs => (h4 s hs).continuousAt.continuousWithinAt)
        (fun s hs => (h4 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (b p)
        ⟨(hb p hp').le, le_rfl⟩
      simpa only [h0 p hp', (hP p hp').1 i hi] using h5
  · have := (hk p hp).2
    rwa [h_loc_17015, ← fderiv_sub_const η, ← h_loc_17015] at this

theorem polynomial_condition_of_finite_valuation_data : alg_of_size_of_invariant_siegel_quot → uniformization_uniqueness_and_boundary_condition → periodicity_condition := by
  classical
  intro hA hE N q D B hK ι _ _ L H P hN hq hC hH hP
  obtain _ | ⟨φ, L⟩ := L
  · simp at hq
  obtain ⟨hC, hφ, hφ'⟩ := hC
  have h_diff_31 : Differentiable ℝ φ := WeightedIrreducibilityBounds.evaluation_of_pole_order_neg_one hφ
  have hcard : Fintype.card (Option ι) = N + 1 := by rw [Fintype.card_option, hN]
  set L' : List (Mie_100 (Option ι)) := L.map (pull some) with hL'
  have hC' : ProjectiveKobayashiChain D L' := ((hA.1 ι L D D).2.2.2.2.2.2.1 hC).2.2.2 _ some
  set D' := 4 * (N + 2) * (D + 1) with hD'
  have hc := (hA.1 (Option ι) L' D D).2.2.2.2.2.2.1 hC'
  have h_loc_22687 : ∀ k, ∀ f ∈ W L' ^ k, WeightedIrreducibilityBounds f := fun k f hf =>
    (((hA.1 (Option ι) L' D k).2.2.2.2.2.2.2 hc.1).1 f hf).1
  have hmono : ∀ k, k ≤ D' → W L' ^ k ≤ W L' ^ D' := fun k => (hA.1 (Option ι) L' D k).1 D'
  have h_loc_1639 : D ≤ D' := by rw [hD']; nlinarith
  set lift : (ι → ℝ) → Option ι → ℝ := fun x o => o.elim (φ x) x with hlift
  choose G hG h_loc_10555 using fun i => (hA.1 ι L D D).2.2.2.1 φ (H i) (hH i)
  choose Q hQ hQe using fun j => (hA.1 ι L D D).2.2.2.1 φ (deriv_eval_eq_sum_linear_coeff_mul_deriv j φ) (hφ' j)
  set H' : Option ι → Mie_100 (Option ι) := fun o => o.elim 0 G with h_le_7456
  have h_mem_645 : ∀ o, o ≠ none → H' o ∈ W L' ^ D := fun o ho => by
    cases o with
    | none => exact absurd rfl ho
    | some i => exact hG i
  obtain ⟨v, wed_100, h_mem_40, h_loc_1609⟩ := ((hA.1 (Option ι) L' D D).2.2.2.2.2.2.2 hc.1).2 H' none h_mem_645
  rw [hcard] at wed_100
  set g : Mie_100 (Option ι) := fun z => z none - φ fun i => z (some i) with hg
  have hgd := fun z : Option ι → ℝ => show HasFDerivAt g _ z from
    (hasFDerivAt_apply (𝕜 := ℝ) none z).sub ((h_diff_31 _).hasFDerivAt.comp z
      (hasFDerivAt_pi.2 fun i => hasFDerivAt_apply (some i) z))
  have hgf : ∀ z ξ, fderiv ℝ g z ξ = ξ none - fderiv ℝ φ (fun i => z (some i)) fun i => ξ (some i) :=
    fun z ξ => by rw [(hgd z).fderiv]; rfl
  set J : Mie_100 (Option ι) := v none - ∑ j, v (some j) * Q j with blo_104
  have h_loc_23437 : J ∈ W L' ^ D' := by
    refine Submodule.sub_mem _ (hmono _ (by rw [hD']; nlinarith) (wed_100 none))
      (Submodule.sum_mem _ fun j _ => hmono ((N + 1) * (D + D) + D) (by rw [hD']; nlinarith) ?_)
    rw [pow_add]
    exact Submodule.mul_mem_mul (wed_100 _) (hQ j)
  have h_le_5412 : ∀ z, g z = 0 → J z = exists_monic_division_degree_bound v g z := fun z hz => by
    have e : (fun o : Option ι => o.elim (φ fun i => z (some i)) fun i => z (some i)) = z := by
      ext o
      cases o with
      | none => exact (sub_eq_zero.1 hz).symm
      | some i => rfl
    rw [(hA.1 (Option ι) [] 0 0).2.2.2.2.2.1, hgf,
      ← (hA.1 ι [] 0 0).2.2.2.2.2.1 (fun j _ => v (some j) z) φ]
    simp only [blo_104, exists_monic_division_degree_bound, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hQe, e]
  have hg0 : ∀ p, g (lift p) = 0 := fun p => sub_self _
  have h_loc_16021 : ∀ p ∈ P, J (lift p) ≠ 0 := fun p hp => by
    rw [h_le_5412 _ (hg0 p), ← h_loc_1609]
    intro ξ hξ
    have h1 := hξ none
    rw [Function.update_self, hgf, sub_eq_zero] at h1
    have hl : HasFDerivAt lift (ContinuousLinearMap.pi fun o : Option ι =>
        o.elim (fderiv ℝ φ p) fun i => ContinuousLinearMap.proj i) p :=
      hasFDerivAt_pi.2 fun o => by
        cases o with
        | none => exact (h_diff_31 p).hasFDerivAt
        | some i => exact hasFDerivAt_apply i p
    have h2 := (hP p hp).2 (fun i => ξ (some i)) fun i => by
      have h3 := hξ (some i)
      rw [Function.update_of_ne (Option.some_ne_none i)] at h3
      rw [show H i = G i ∘ lift from funext (h_loc_10555 i),
        (((h_loc_22687 _ _ (hG i)).evaluation_of_pole_order_neg_one (lift p)).hasFDerivAt.comp p hl).fderiv,
        ContinuousLinearMap.comp_apply, ← h3]
      congr 1
      ext o
      cases o with
      | none => exact h1.symm
      | some i => rfl
    ext o
    cases o with
    | none => rw [h1, h2, map_zero]; rfl
    | some i => exact congrFun h2 i
  have hli : Function.Injective lift := fun x y h => funext fun i => congrFun h (some i)
  refine (card_le_card_mul_of_bounded_fibers (Q := Bool × Option ι)
    (fun p c => 0 < (if c.1 then (1 : ℝ) else -1) * J (lift p) ∧ v c.2 (lift p) ≠ 0) P (3 * B)
    (fun p hp => ?_) fun c P' hP' hc' => ?_).trans (le_of_eq ?_)
  · obtain ⟨j, hj⟩ : ∃ j, v j (lift p) ≠ 0 := by
      by_contra h0
      push Not at h0
      exact h_loc_16021 p hp (by simp [blo_104, h0])
    rcases lt_or_gt_of_ne (h_loc_16021 p hp) with h | h
    · exact ⟨(false, j), by simpa using h, hj⟩
    · exact ⟨(true, j), by simpa using h, hj⟩
  · rw [← Finset.card_image_of_injective P' hli]
    refine polynomial_space_vanishing_bound hA hE (L := L') (D := D') (by rw [hD']; nlinarith) (h_loc_22687 D')
      (fun H P h1 h2 => hK (Option ι) L' H P hcard (by simpa [hL'] using hq) (hc.2.1 D' h_loc_1639) h1 h2)
      (H := H') (v := v) (a := none) (j := c.2) (g := g) (ε := if c.1 then (1 : ℝ) else -1)
      (J := (if c.1 then (1 : ℝ) else -1) • J) (fun o ho => hmono D h_loc_1639 (h_mem_645 o ho))
      (fun o => h_loc_22687 _ _ (wed_100 o))
      (hmono ((N + 1) * (D + D) + (N + 1) * (D + D)) (by rw [hD']; nlinarith) ?_) h_mem_40
      (fun f x => (h_loc_1609 f x).2) (fun z => (hgd z).differentiableAt) (by split_ifs <;> norm_num)
      (Submodule.smul_mem _ _ h_loc_23437) (fun z hz => by rw [← h_le_5412 z hz]; rfl) _ fun z hz => ?_
    · rw [pow_add]
      exact Submodule.mul_mem_mul (wed_100 _) (wed_100 _)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨fun o ho => ?_, hg0 p, (hc' p hp).1, (hc' p hp).2⟩
      cases o with
      | none => exact absurd rfl ho
      | some i => exact (h_loc_10555 i p).symm.trans ((hP p (hP' hp)).1 i)
  · rw [Fintype.card_prod, Fintype.card_bool, hcard]; ring

end LinearApproximation
