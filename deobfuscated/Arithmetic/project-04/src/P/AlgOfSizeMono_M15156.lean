import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace integral_valuation_specialization_holds

theorem alg_111 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev reconstruction_field {d : ℕ} (X : CharZeroCoordinateData d) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem scale_error_le_fourth_pow {d s : ℕ} (X : CharZeroCoordinateData d) (hy : X.Inv_100 s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem derivation_height_ne_zero {d : ℕ} (X : CharZeroCoordinateData d) : derivation_height X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold derivation_height
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem mul_inv_mem_iff_valuation_le {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have wed_100 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ wed_100]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ wed_100

variable {G : ℕ → ℕ}

theorem alg_of_size_derivation_height_1 (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {d s : ℕ} (X : CharZeroCoordinateData d)
    (hy : X.Inv_100 s X.y) (u : Fin X.n → X.K) (hu : ∀ i, Alg_102 (G s) X.τ (u i)) :
    Alg_102 (G^[4] s) X.τ (derivation_height X.D u) := by
  obtain ⟨h_mem_1466, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := scale_error_le_fourth_pow X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.weight_lt_of_boundary_bound s).le
  have hc : ∀ j i, Alg_102 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (h_mem_1466 (reconstruction_field X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have has_deriv_at_radial_eval : ∀ j i, Alg_102 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (reconstruction_field X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have h_loc_576 : ∀ j i, Alg_102 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (h_mem_1466 (reconstruction_field X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (h_mem_1466 (reconstruction_field X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (has_deriv_at_radial_eval j i)
      (alg_111 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.le_iterate_of_growth 3 s)
  exact (hR (reconstruction_field X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => h_loc_576 a i)

end integral_valuation_specialization_holds

theorem integral_valuation_specialization_holds : integral_valuation_specialization := by
  classical
  have mono := @integral_valuation_specialization_holds.alg_111
  have mem_iff := @integral_valuation_specialization_holds.mul_inv_mem_iff_valuation_le
  intro G G' hGG' hL hC h_mem_130 h_loc_19122 s d m N X e b hy he hm hb
  have hG : Num_100 G := hGG'.1
  have hL' := hL
  obtain ⟨h_mem_1466, hR, -⟩ := hL'
  have hn : X.n ≤ s := integral_valuation_specialization_holds.scale_error_le_fourth_pow X hy
  obtain ⟨h_loc_21430, h_loc_11990, h_arg_1516⟩ : ∃ O, IsDivisorial_1 X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold CharZeroCoordinateData.valuation_subring_derivation_condition at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (integral_valuation_specialization_holds.reconstruction_field X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.weight_lt_of_boundary_bound s).le)
  obtain ⟨DifferentialGeneratingSystem, h_le_5518, h_arg_5661⟩ : ∃ DifferentialGeneratingSystem : Finset (Fin X.n → X.K),
      (∀ u, u ∈ DifferentialGeneratingSystem ↔ ∀ i, Alg_102 (G s) X.τ (u i)) ∧ DifferentialGeneratingSystem.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.pow_le_span_bounded_monomials (i := 2) hcard (hn.trans (hG.le_iterate_of_growth 2 s))
  have hy0 := h_mem_1466 (integral_valuation_specialization_holds.reconstruction_field X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have h_mem_2368 : ∀ i, Alg_102 (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have h_mem_433 : X.τ ∈ DifferentialGeneratingSystem := (h_le_5518 _).2 h_mem_2368
  obtain ⟨u₀, h_mem_1062, hmax⟩ := DifferentialGeneratingSystem.exists_max_image (fun u => h_loc_21430.valuation (derivation_height X.D u))
    ⟨_, h_mem_433⟩
  set J := derivation_height X.D u₀ with blo_104
  have h_loc_16021 : J ≠ 0 := by
    intro h0
    have h1 := hmax _ h_mem_433
    rw [h0, map_zero] at h1
    exact integral_valuation_specialization_holds.derivation_height_ne_zero X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : Alg_102 (G^[4] s) X.τ J :=
    integral_valuation_specialization_holds.alg_of_size_derivation_height_1 hG hL X hy u₀ ((h_le_5518 _).1 h_mem_1062)
  have hls : Alg_102 (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : Bounded_1 (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (bombieri_lang_height_conjecture_holds_1 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((bombieri_lang_height_conjecture_holds_1 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (bombieri_lang_height_conjecture_holds_1 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.le_iterate_of_growth 4 s)) h1
    have h1 : Bounded_1 (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (bombieri_lang_height_conjecture_holds_1 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (integral_valuation_specialization_holds.reconstruction_field X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ h_loc_16021],
        by simp [pow_ne_zero _ h_loc_16021]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ h_loc_21430 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ DifferentialGeneratingSystem} ⊕ Fin X.n → X.K := Sum.elim (fun u => derivation_height X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ DifferentialGeneratingSystem} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ DifferentialGeneratingSystem} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ h_loc_21430 := fun q => by simpa using h_loc_11990.1 q
  have hcont : rationals_and_tuple_mem_valuation_subring h_loc_21430 w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ h_loc_21430
    rcases eqv.symm k with u | i
    · exact (mem_iff h_loc_21430 h_loc_16021).2 (hmax _ u.2)
    · show (if X.τ i ∈ h_loc_21430 then X.τ i else (X.τ i)⁻¹) ∈ h_loc_21430
      split_ifs with h
      · exact h
      · exact (h_loc_21430.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ h_loc_21430
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.Inv_100 (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.lev_100 (hG.up h_arg_5661 (by norm_num)) (hn.trans (hG.le_iterate_of_growth 3 s)))
        (by norm_num)
    · show Alg_102 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := integral_valuation_specialization_holds.alg_of_size_derivation_height_1 hG hL X hy u.1 ((h_le_5518 _).1 u.2)
        have h2 := (h_mem_1466 (integral_valuation_specialization_holds.reconstruction_field X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (h_mem_1466 (integral_valuation_specialization_holds.reconstruction_field X) (G^[5] s) _ _
          (mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (h_mem_1466 (integral_valuation_specialization_holds.reconstruction_field X) (G s) _ _ (h_mem_2368 i) (h_mem_2368 i)).2.2.2.1
        show Alg_102 _ X.τ (if X.τ i ∈ h_loc_21430 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) (h_mem_2368 i)
        · exact mono (hG.iterate_le_size_add_mul (i := 2) (by norm_num) le_rfl) h2
  have uniform_points_of_torsion_orbit_sum : X.Inv_100 (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.le_iterate_of_growth 6 s), fun i => mono (hG.le_iterate_of_growth 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ h_loc_21430 := fun h =>
    h_arg_1516 u₀ ((mem_iff h_loc_21430 (pow_ne_zero _ h_loc_16021)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', h_loc_18716, hcont', h_loc_9992⟩ := h_loc_19122 (G^[6] s) d _ X w _ h_loc_21430 uniform_points_of_torsion_orbit_sum hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, h_loc_9992, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := h_loc_18716
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, h_loc_493⟩
    obtain ⟨u, hu, hle⟩ := h_mem_130 s d m N X e hy he hm f hfe h_loc_493 O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (h_le_5518 _).2 hu.2⟩)
    have log_height_rat_cast_le_1 := hcont'.2 k
    rw [hk] at log_height_rat_cast_le_1
    have h_loc_3793 := (mem_iff O' h_loc_16021).1 log_height_rat_cast_le_1
    refine (mem_iff O' (pow_ne_zero _ h_loc_16021)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' h_loc_3793 m)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
