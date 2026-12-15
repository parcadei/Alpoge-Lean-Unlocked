module
public import P.DerivationMvPolynomialAeval_M84166

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

private def series_coordinate {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F) (i : ι) :
    series_subalgebra x w :=
  ⟨w i, formal_series_relation_apply i⟩

private theorem coe_series_subalgebra_aeval {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (P : MvPolynomial ι F) :
    ((aeval (series_coordinate x w) P : series_subalgebra x w) : MvPowerSeries T F) = aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [h, series_coordinate]

private theorem derivation_mv_polynomial_aeval_eq_sum {σ R B : Type} [Fintype σ] [CommRing R] [CommRing B]
    [Algebra R B] (φ : MvPolynomial σ R →ₐ[R] B) (d : Derivation R B B) (P : MvPolynomial σ R) :
    d (φ P) = ∑ l, φ (MvPolynomial.pderiv l P) * d (φ (X l)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n h =>
    have hX : ∑ l, φ p * φ (MvPolynomial.pderiv l (X n)) * d (φ (X l)) = φ p * d (φ (X n)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro l _ hl
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hl)]
      · simp
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      hX]
    rw [h, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem coordinate_series_lift {ι F L : Type} [Fintype ι] [Field F] [Field L]
    [Algebra F L] {T : Finset ι} {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F}
    (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) {w : ι → MvPowerSeries T F}
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0)
    (ψ : series_subalgebra x w →ₐ[F] L) (D : Derivation F L L) (f : series_subalgebra x w) :
    D (ψ f) = ∑ t : T, D (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩ := by
  classical
  let b : ι → series_subalgebra x w := series_coordinate x w
  have hb : ∀ P : MvPolynomial ι F,
      ((aeval b P : series_subalgebra x w) : MvPowerSeries T F) = aeval w P :=
    coe_series_subalgebra_aeval
  let pd : T → series_subalgebra x w → series_subalgebra x w := fun t g =>
    ⟨MvPowerSeries.pderiv t (g : MvPowerSeries T F),
      (mem_series_subalgebra_iff.mp g.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩
  have hpd : ∀ t g, ((pd t g : series_subalgebra x w) : MvPowerSeries T F) =
      MvPowerSeries.pderiv t (g : MvPowerSeries T F) := fun _ _ => rfl
  let δ : series_subalgebra x w → L := fun g => ∑ t : T, D (ψ (b t)) * ψ (pd t g)
  change D (ψ f) = δ f
  have h_loc_24616 : ∀ P : MvPolynomial ι F,
      D (ψ (aeval b P)) = ∑ l, ψ (aeval b (MvPolynomial.pderiv l P)) * D (ψ (b l)) := by
    intro P
    simpa using derivation_mv_polynomial_aeval_eq_sum (ψ.comp (aeval b)) D P
  have h_loc_4623 : ∀ t (P : MvPolynomial ι F),
      pd t (aeval b P) = ∑ l, aeval b (MvPolynomial.pderiv l P) * pd t (b l) := by
    intro t P
    apply Subtype.ext
    rw [hpd, hb, derivation_mv_polynomial_aeval_eq_sum (aeval w) (MvPowerSeries.pderiv t) P]
    push_cast [hb, hpd]
    simp [b, series_coordinate]
  let h_loc_15439 : ι → MvPolynomial ι F := fun i => MvPolynomial.map (algebraMap ℤ F) (coordinate_polynomials_1 i)
  have hρ : ∀ i ∉ T, aeval b (h_loc_15439 i) = 0 := by
    intro i hi
    apply Subtype.ext
    rw [hb, ZeroMemClass.coe_zero]
    exact (MvPolynomial.aeval_map_algebraMap F w (coordinate_polynomials_1 i)).trans (hw i hi)
  have exi_115 : ∀ q : MvPolynomial ι ℤ,
      eval x (MvPolynomial.map (algebraMap ℤ F) q) = aeval x q := by
    intro q
    rw [eval_map, aeval_def]
  have hc : ∀ P : MvPolynomial ι F, MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
    intro P
    simpa using
      constant_coeff_mul_eval (x := x) hw0 (f := aeval w P) (G := P) (H := 1)
        (by simp)
  have eva_108 : ∀ g : series_subalgebra x w,
      MvPowerSeries.constantCoeff (g : MvPowerSeries T F) ≠ 0 → ψ g ≠ 0 := by
    intro g hg h0
    have hi : formal_series_relation x w (g : MvPowerSeries T F)⁻¹ := formal_series_relation.exi_104 hw0 g.2 hg
    have h1 : g * ⟨_, hi⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hg)
    have h2 := congrArg ψ h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  have h_loc_20684 : ∀ t, pd t 0 = 0 := fun t => Subtype.ext (by simp [hpd])
  have h_loc_23545 : ∀ t s : T, pd t (b s) = if s = t then 1 else 0 := by
    intro t s
    apply Subtype.ext
    rw [hpd]
    simp only [b, series_coordinate]
    rw [h_mem_1890 s, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [MvPowerSeries.pderiv_X_of_ne h]
  have h_loc_11691 : (Matrix.of fun i l : ι => if i ∈ T then (if i = l then (1 : F) else 0) else
      eval x (MvPolynomial.pderiv l (h_loc_15439 i))).det ≠ 0 := by
    intro h
    obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply wed_100
    refine hx.2 v (fun l hl => ?_) (fun i hi => ?_)
    · simpa [Matrix.mulVec, dotProduct, hl] using congrFun h_loc_24619 l
    · have := congrFun h_loc_24619 i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply, h_loc_15439,
        MvPolynomial.pderiv_map, exi_115] at this
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h_loc_22807 : ∀ l, D (ψ (b l)) = δ (b l) := by
    let v : ι → L := fun l => D (ψ (b l)) - δ (b l)
    suffices wed_100 : v = 0 from fun l => sub_eq_zero.mp (congrFun wed_100 l)
    let M : Matrix ι ι (series_subalgebra x w) := Matrix.of fun i l =>
      if i ∈ T then (if i = l then 1 else 0) else aeval b (MvPolynomial.pderiv l (h_loc_15439 i))
    have hM : MvPowerSeries.constantCoeff ((M.det : series_subalgebra x w) : MvPowerSeries T F)
        ≠ 0 := by
      have e := RingHom.map_det
        (MvPowerSeries.constantCoeff.comp (series_subalgebra x w).val.toRingHom) M
      rw [RingHom.comp_apply] at e
      convert h_loc_11691 using 2
      rw [show ((M.det : series_subalgebra x w) : MvPowerSeries T F) =
        (series_subalgebra x w).val.toRingHom M.det from rfl, e]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, RingHom.comp_apply]
      split_ifs
      · simp
      · simp
      · exact (congrArg MvPowerSeries.constantCoeff (hb _)).trans (hc _)
    have dif_105 : (M.map ψ).det ≠ 0 := by
      rw [show M.map ψ = (ψ : series_subalgebra x w →+* L).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact eva_108 _ hM
    by_contra wed_100
    apply dif_105
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, wed_100, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, M, Pi.zero_apply]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, apply_ite ψ, map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp only [v, δ, sub_eq_zero]
      obtain ⟨s, rfl⟩ : ∃ s : T, (s : ι) = i := ⟨⟨i, hi⟩, rfl⟩
      rw [Finset.sum_eq_single s]
      · simp [h_loc_23545]
      · intro t _ ht
        simp [h_loc_23545, Ne.symm ht]
      · simp
    · simp only [hi, ite_false]
      have e1 : ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_loc_15439 i))) * D (ψ (b l)) = 0 := by
        rw [← h_loc_24616, hρ i hi, map_zero, map_zero]
      have e2 : ∀ t, ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_loc_15439 i))) * ψ (pd t (b l)) = 0 := by
        intro t
        have := congrArg ψ (h_loc_4623 t (h_loc_15439 i))
        rw [hρ i hi, h_loc_20684, map_zero, map_sum] at this
        simpa [map_mul] using this.symm
      calc ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_loc_15439 i))) * v l
          = ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_loc_15439 i))) * D (ψ (b l)) -
              ∑ t : T, D (ψ (b t)) *
                ∑ l, ψ (aeval b (MvPolynomial.pderiv l (h_loc_15439 i))) * ψ (pd t (b l)) := by
            simp only [v, δ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [e1, e2]
  have h_loc_21067 : ∀ P : MvPolynomial ι F, D (ψ (aeval b P)) = δ (aeval b P) := by
    intro P
    rw [h_loc_24616]
    change _ = ∑ t : T, D (ψ (b t)) * ψ (pd t (aeval b P))
    simp only [h_loc_4623, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h_loc_22807 l]
    simp only [δ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h_loc_18410 : ∀ g h : series_subalgebra x w, δ (g * h) = ψ g * δ h + ψ h * δ g := by
    intro g h
    have h_loc_14351 : ∀ t, pd t (g * h) = g * pd t h + h * pd t g := fun t => Subtype.ext (by
      simp only [hpd, Subalgebra.coe_add, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul])
    simp only [δ, h_loc_14351, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨G, H, hH, h_arg_9341⟩ := mem_series_subalgebra_iff.mp f.2
  have hS : f * aeval b H = aeval b G :=
    Subtype.ext (by rw [Subalgebra.coe_mul, hb, hb]; exact h_arg_9341)
  have h1 := congrArg (fun g => D (ψ g)) hS
  have h2 := congrArg δ hS
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_loc_21067] at h1
  rw [h_loc_18410, ← h_loc_21067] at h2
  have key : ψ (aeval b H) * D (ψ f) = ψ (aeval b H) * δ f := by
    linear_combination h1 - h2 + ψ f * h_loc_21067 H
  exact mul_left_cancel₀ (eva_108 _ (by rw [hb, hc]; exact hH)) key

end Corollaries_1.GeneratedCotangent_1
