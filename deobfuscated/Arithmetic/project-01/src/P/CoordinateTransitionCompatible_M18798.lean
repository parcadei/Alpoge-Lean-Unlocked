module
public import P.SpecializedRootWithUnitValues_M31991

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.subfield_valuation_restriction_condition
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : AbsoluteValueExtensionPoint) (g : ℕ)

def coefficient_subring : Subring (MvPolynomial (Fin g) base_field) where
  carrier := {P | ∀ d, s.v (P.coeff d) ≤ 1}
  mul_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by
      rw [map_mul]; exact mul_le_one' (hP _) (hP' _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_add]; exact Valuation.map_add_le _ (hP d) (hP' d)
  zero_mem' d := by simp
  neg_mem' {P} hP d := by simpa using hP d

def coefficient_subring_3 : Subring (MvPolynomial (Fin g) base_field)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ coefficient_subring s g}
  mul_mem' {N N'} hN hN' k := by
    rw [coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hN _) (hN' _)
  one_mem' k := by
    rw [coeff_one]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  add_mem' {N N'} hN hN' k := by
    rw [coeff_add]; exact Subring.add_mem _ (hN k) (hN' k)
  zero_mem' k := by simpa using Subring.zero_mem _
  neg_mem' {N} hN k := by simpa using Subring.neg_mem _ (hN k)

variable {s g}

theorem constant_mem_polynomial_family {P : MvPolynomial (Fin g) base_field} (hP : P ∈ coefficient_subring s g) : C P ∈ coefficient_subring_3 s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem variable_mem_integral_polynomials_1 : (X : (MvPolynomial (Fin g) base_field)[X]) ∈ coefficient_subring_3 s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem derivative_mem {N : (MvPolynomial (Fin g) base_field)[X]} (hN : N ∈ coefficient_subring_3 s g) :
    derivative N ∈ coefficient_subring_3 s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def valuation_pair_subring {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_loc_21736, h2', h_loc_24669⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 h_loc_21736
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 h_loc_24669
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_loc_21736, h2', h_loc_24669⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 h_loc_21736, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 h_loc_24669
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem mem_valuation_pair_iff {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ valuation_pair_subring w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem valuation_aeval_le_one_8 (s : AbsoluteValueExtensionPoint) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : base_field →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → base_field) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (h_loc_4551 : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : base_field) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (h_le_5623 : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) base_field)[X]} (hN : N ∈ coefficient_subring_3 s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) base_field →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ valuation_pair_subring w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((mem_valuation_pair_iff w ρ).2 ⟨hz, by simpa [hι] using he, h_le_5623⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (mem_valuation_pair_iff w ρ).2 ⟨hX i, by simpa [hι] using ht i, h_loc_4551 i⟩)
    exact (mem_valuation_pair_iff w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
  have h1 : (N.eval₂ Φ (z, ι e)).1 = N.eval₂ (MvPolynomial.eval₂Hom ι X) z := by
    have hc : (RingHom.fst L L).comp Φ = MvPolynomial.eval₂Hom ι X :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.fst L L) (z, ι e)
    rw [hc] at this; simpa using this
  have h2 : (N.eval₂ Φ (z, ι e)).2 = ι ((N.map (MvPolynomial.eval t)).eval e) := by
    have hc : (RingHom.snd L L).comp Φ = ι.comp (MvPolynomial.eval t) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.snd L L) (z, ι e)
    rw [hc] at this
    rw [eval_map, Polynomial.hom_eval₂]; simpa using this
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := (mem_valuation_pair_iff w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩

theorem valuation_root_le_one_1 {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
    (hc : ∀ i, w (p.coeff i) ≤ 1) {x : L} (hx : p.eval x = 0) : w x ≤ 1 := by
  by_contra h
  push_neg at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < w (x ^ p.natDegree) := by
    refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (p.coeff i) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = w x ^ i := one_mul _
      _ < w x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have := Valuation.map_add_eq_of_lt_left w hlt
  rw [← heval, hx, map_zero] at this
  exact pow_ne_zero _ ((w.ne_zero_iff).2 hx0) (by rw [map_pow] at this; exact this.symm)

section Clear
variable {s : AbsoluteValueExtensionPoint} {g : ℕ} {E : Type*} [Field E] [Algebra base_field E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def weighted_extension_condition (s : AbsoluteValueExtensionPoint) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) base_field,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem coordinate_transition_compatible (h_loc_19293 : weighted_extension_condition u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ coefficient_subring s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ coefficient_subring_3 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ coefficient_subring s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ coefficient_subring_3 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := h_loc_19293 _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (constant_mem_polynomial_family fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (constant_mem_polynomial_family (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ variable_mem_integral_polynomials_1 _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem exists_integral_polynomial_lift (h_loc_19293 : weighted_extension_condition u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ coefficient_subring s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ coefficient_subring_3 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := coordinate_transition_compatible h_loc_19293 p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (constant_mem_polynomial_family hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, h_loc_21562⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (constant_mem_polynomial_family hD') hN, ?_⟩
      rw [Polynomial.map_mul, h_loc_21562, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem adjoin_generators_eq_top_1 {F : Type*} [Field F] [Algebra base_field F] {g : ℕ} (T : Fin g → F) :
    adjoin base_field (Set.range fun i => (⟨T i, subset_adjoin base_field _ ⟨i, rfl⟩⟩ : adjoin base_field (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin base_field (Set.range T) ≤ (adjoin base_field (Set.range fun i =>
      (⟨T i, subset_adjoin base_field _ ⟨i, rfl⟩⟩ : adjoin base_field (Set.range T)))).map (adjoin base_field (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin base_field _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, h_le_8669⟩ := hle x.2
  rwa [show m = x from Subtype.ext h_le_8669] at hm

set_option maxHeartbeats 1000000 in
theorem valuation_criterion_of_continuity (hP : specialized_root_with_unit_values) (hR : eventually_chart_map_compatible) : admissibility_core_condition := by
  intro _ h_loc_15241 hGE h_le_822 h_loc_7162 h_loc_5202 hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin base_field (Set.range T) with hK
  set h_loc_18727 : Fin g → K := fun i => ⟨T i, subset_adjoin base_field _ ⟨i, rfl⟩⟩ with h_arg_6965
  have h_loc_20939 : adjoin base_field (Set.range h_loc_18727) = ⊤ := adjoin_generators_eq_top_1 T
  have h_loc_17634 : ∀ P : MvPolynomial (Fin g) base_field, algebraMap K F (MvPolynomial.aeval h_loc_18727 P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := base_field) h_loc_18727) := by
    have h' : AlgebraicIndependent base_field (IsScalarTower.toAlgHom base_field K F ∘ h_loc_18727) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have h_loc_3055 : IntegralValuationPresentation s.v u h_loc_18727 := fun P => by
    rw [hu, Valuation.comap_apply, h_loc_17634]; exact hch.pow_dvd_of_mem_sup_span P
  obtain ⟨h_arg_64, h_loc_19293⟩ := h_loc_7162 base_field K g h_loc_18727 s s.v u (h_le_822 s).1 h_loc_20939 h_loc_3055
  obtain ⟨-, hrep⟩ := h_loc_5202 K F s v y h_arg_64 hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with h_arg_13
  have h_mem_2061 : q ∈ Ps := Finset.mem_insert_self _ _
  have h_mem_899 : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have h_mem_492 : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, h_loc_14607, hN⟩ := exists_integral_polynomial_lift (s := s) h_loc_19293 Ps hPs
  choose! N h_loc_17631 h_loc_6018 using hN
  set d := MvPolynomial.aeval h_loc_18727 D with hd
  have h_loc_17076 : v (algebraMap K F d) = 1 := h_loc_14607
  have h_loc_19682 : ∀ M : (MvPolynomial (Fin g) base_field)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval h_loc_18727).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval h_loc_18727).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => h_loc_17634 P]
  set Q := N q with h_loc_22225
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with h_loc_7129
  have h_loc_11629 : Q.map (MvPolynomial.aeval h_loc_18727).toRingHom = C d * q := h_loc_6018 q h_mem_2061
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff h_loc_11629
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval h_loc_18727).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := valuation_root_le_one_1 v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have h_mem_879 : G ∈ coefficient_subring_3 s g := Subring.mul_mem _ (Subring.mul_mem _
    (derivative_mem (h_loc_17631 q h_mem_2061)) (Subring.prod_mem _ fun r hr => h_loc_17631 _ (h_mem_492 r hr)))
    (constant_mem_polynomial_family hD)
  have h_ne_zero_368 : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [h_loc_19682, h_loc_11629, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have h_loc_14433 : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← h_loc_17634]; exact h_loc_17076
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval h_loc_18727).toRingHom)) = 1 := fun r hr => by
    rw [h_loc_6018 _ (h_mem_492 r hr), map_mul, aeval_C, map_mul, h_loc_17076, one_mul]; exact (hab r hr).2.1
  have h_loc_17460 : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [h_loc_19682]
    have e1 : G.map (MvPolynomial.aeval h_loc_18727).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval h_loc_18727).toRingHom) * C d := by
      rw [h_loc_7129, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, h_loc_11629,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, h_loc_17076,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact h_loc_17076)
  obtain ⟨t, η, ht, hη, h_loc_18107, h_loc_9617, h_loc_2815⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => h_loc_17631 q h_mem_2061 k d) (fun k d => h_mem_879 k d) h_ne_zero_368 h_loc_14433 h_loc_17460
  rw [hlc] at h_loc_9617
  set LocalConjugateCompatibility : Fin g → K := fun i => (h_loc_18727 i - algebraMap base_field K (t i)) / algebraMap base_field K c with h_arg_4113
  have h_le_8713 : algebraMap base_field K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_loc_21757 : ∀ i, h_loc_18727 i = algebraMap base_field K c * LocalConjugateCompatibility i + algebraMap base_field K (t i) := fun i => by
    simp only [h_arg_4113]; rw [mul_comm, div_mul_cancel₀ _ h_le_8713, sub_add_cancel]
  have h_loc_3739 : adjoin base_field (Set.range LocalConjugateCompatibility) = ⊤ := by
    rw [eq_top_iff, ← h_loc_20939, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [h_loc_21757 i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have h_loc_5325 : AlgebraicIndependent base_field LocalConjugateCompatibility := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) base_field →ₐ[base_field] MvPolynomial (Fin g) base_field :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) base_field →ₐ[base_field] MvPolynomial (Fin g) base_field :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have h_loc_21455 : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id base_field _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval LocalConjugateCompatibility = (MvPolynomial.aeval h_loc_18727).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, h_arg_4113, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective h_loc_21455)
  obtain ⟨wei_121, hw0⟩ := hGE base_field K g LocalConjugateCompatibility s.v h_loc_5325 h_loc_3739
  obtain ⟨h_arg_4938, -⟩ := h_loc_7162 base_field K g LocalConjugateCompatibility s s.v wei_121 (h_le_822 s).1 h_loc_3739 hw0
  have h_loc_12537 : IntegralDifferentialBasis wei_121 LocalConjugateCompatibility := hEF.2 K s wei_121 g LocalConjugateCompatibility h_loc_3739 hw0
  obtain ⟨w, hw⟩ := h_loc_15241 K (AlgebraicClosure K) wei_121
  set ι : base_field →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap base_field K) with h_arg_7691
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [h_arg_7691, RingHom.comp_apply, hw, h_arg_4938.const]
  set differential_terms : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (h_loc_18727 i) with h_arg_4153
  have h_loc_8339 : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval h_loc_18727).toRingHom =
      MvPolynomial.eval₂Hom ι differential_terms :=
    MvPolynomial.ringHom_ext (fun x => by simp [h_arg_7691]) (fun i => by simp [h_arg_4153])
  have h_le_3843 : ∀ i, w (differential_terms i) ≤ 1 ∧ w (differential_terms i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (differential_terms i - ι (t i)) ≤ s.v c := by
      have e : differential_terms i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap base_field K c * LocalConjugateCompatibility i) := by
        show algebraMap K _ (h_loc_18727 i) - algebraMap K _ (algebraMap base_field K (t i)) = _
        rw [← map_sub, h_loc_21757 i, add_sub_cancel_right]
      rw [e, hw, map_mul, h_arg_4938.const]
      calc s.v c * wei_121 (LocalConjugateCompatibility i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (h_loc_12537.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : differential_terms i = (differential_terms i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) base_field)[X]}, M ∈ coefficient_subring_3 s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι differential_terms) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι differential_terms) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz h_le_5623 => valuation_aeval_le_one_8 s w (s.v c) ι hι differential_terms t (fun i => (h_le_3843 i).1) ht (fun i => (h_le_3843 i).2) z η hz
      hη h_le_5623 hM
  have h_le_7100 : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have h_loc_24736 := fun {M : (MvPolynomial (Fin g) base_field)[X]} (hM : M ∈ coefficient_subring_3 s g) =>
    hcong hM (ι η) h_le_7100 (by simp)
  have h_loc_4797 : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι differential_terms) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← h_loc_8339, ← Polynomial.map_map, h_loc_6018 p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have h_loc_15939 : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι differential_terms) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← h_loc_8339, ← Polynomial.map_map, h_loc_11629, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have h_ne_zero_238 : MvPolynomial.eval₂Hom ι differential_terms D = algebraMap K (AlgebraicClosure K) d := by rw [← h_loc_8339]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have h_loc_13154 : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← h_loc_2815, h_loc_7129, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have height_bound_prod : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (h_loc_24736 (h_loc_17631 _ (h_mem_492 r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (h_loc_24736 (derivative_mem (h_loc_17631 q h_mem_2061))).2.1 height_bound_prod)
    h_loc_9617.le h_loc_13154
  obtain ⟨h_ne_zero_1170, hP1⟩ := hunit _ _ (h_loc_24736 (derivative_mem (h_loc_17631 q h_mem_2061))).2.1 height_bound_prod h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (h_loc_24736 (h_loc_17631 _ (h_mem_492 r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (h_loc_24736 (h_loc_17631 _ (h_mem_492 r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have h_le_6417 : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (h_loc_24736 (constant_mem_polynomial_family hD)).2.2
    rw [eval₂_C, map_C, eval_C, h_ne_zero_238] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_loc_9617]; exact hc1))
    rwa [hι, h_loc_9617] at this
  have h_le_2312 : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (h_loc_24736 (h_loc_17631 q h_mem_2061)).2.2
    rw [h_loc_4797 q h_mem_2061, h_loc_18107, map_zero, sub_zero, map_mul, h_le_6417, one_mul] at h
    exact h
  have h_loc_14931 : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (h_loc_24736 (derivative_mem (h_loc_17631 q h_mem_2061))).2.2
    rw [h_loc_15939] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_ne_zero_1170]; exact hc1))
    rwa [map_mul, h_le_6417, one_mul, hι, h_ne_zero_1170] at this
  have h_le_8028 : ∀ i, wei_121 (q.coeff i) ≤ 1 := fun i => by
    have h1 := (h_loc_24736 (constant_mem_polynomial_family (h_loc_17631 q h_mem_2061 i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι differential_terms (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) h_loc_11629
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← h_loc_8339]; rfl
    rwa [e, map_mul, h_le_6417, one_mul, hw] at h1
  obtain ⟨z, h_loc_8595, h_mem_212, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact h_le_8028 i) h_le_7100 h_le_2312 hc1 h_loc_14931
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ h_le_7100 (h_mem_212.trans hc1.le)
  have h_le_5623 : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact h_mem_212
  have h_mem_1421 : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact h_loc_8595⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, h_mem_1421⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with h_loc_3056
  have h_loc_4094 : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, h_mem_1421⟩
    rw [← e] at this
    exact this
  have h_loc_7227 : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have h_loc_24882 : ∀ x : base_field, φ (algebraMap base_field F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply base_field K F, h_loc_7227]; rfl
  have h_loc_7672 : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, h_loc_4094, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have h_loc_19805 : ∀ x, v' x = w (φ x) := fun x => rfl
  have h_loc_841 : v'.comap (algebraMap K F) = wei_121 := Valuation.ext fun x => by
    rw [Valuation.comap_apply, h_loc_19805, h_loc_7227, hw]
  have h_loc_11860 : OpenFlagRestriction K v' y := ⟨hy.1, hy.2.1, fun i => by rw [h_loc_19805, h_loc_7227, hw]; exact h_le_8028 i, by
    rw [h_loc_19805, h_loc_7672, ← derivative_map]; exact hz'⟩
  have h_loc_3857 : LocallyScaledValuation s (v'.comap (algebraMap K F)) := h_loc_841 ▸ h_arg_4938
  obtain ⟨h_arg_756, -⟩ := h_loc_5202 K F s v' y h_loc_3857 h_loc_11860
  have hframe := hEF.1 K F s v' y g LocalConjugateCompatibility h_loc_3857 h_loc_11860 (h_loc_841 ▸ h_loc_12537)
  refine ⟨v', t, h_arg_756, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, h_arg_4113, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, h_loc_18372⟩ := hab r hr
    obtain ⟨harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ := hcong (h_loc_17631 _ (h_mem_899 r hr)) z hzw h_le_5623
    obtain ⟨hb1, -, h_mem_2364⟩ := hcong (h_loc_17631 _ (h_mem_492 r hr)) z hzw h_le_5623
    rw [h_loc_4797 _ (h_mem_899 r hr)] at harnack_imaginary_part analytic_germ_condition_holds
    rw [h_loc_4797 _ (h_mem_492 r hr)] at h_mem_2364
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with h_arg_7427
    have hβ : s.v β = 1 := hbt r hr
    set witt_places := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_loc_17364
    set NaturalMatrixEmbedding := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_loc_3752
    have h_loc_13584 : w NaturalMatrixEmbedding = 1 := by
      have := Valuation.map_eq_of_sub_lt w (h_mem_2364.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * NaturalMatrixEmbedding = witt_places := by
      have h := congrArg φ h_loc_18372
      rw [map_mul, h_loc_7672, h_loc_7672] at h
      rw [h_loc_17364, h_loc_3752, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, h_loc_13584, mul_one] at h
      rw [h]; exact harnack_imaginary_part
    have h_ne_zero_1056 : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact polynomial_differentiation, ?_⟩
    rw [h_loc_19805, map_sub, h_loc_24882, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - NaturalMatrixEmbedding) + (witt_places - ι α)) / ι β := by
      rw [eq_div_iff h_ne_zero_1056, sub_mul, div_mul_cancel₀ _ h_ne_zero_1056]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ analytic_germ_condition_holds
    rw [map_mul]
    calc w (φ r) * w (ι β - NaturalMatrixEmbedding) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact h_mem_2364)
      _ = s.v c := one_mul _

end w_arith.AbelianHeights_1.Dual.subfield_valuation_restriction_condition
