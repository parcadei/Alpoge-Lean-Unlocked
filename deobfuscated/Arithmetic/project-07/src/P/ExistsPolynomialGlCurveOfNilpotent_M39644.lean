module
public import P.DifferentialPointConfiguration_M63776
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

variable {σ : Type}

private def specialise_1 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem eval_specialise {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (specialise_1 y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem specialise_ne_zero {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : specialise_1 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem nat_degree_specialise_le {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded_1 g H) : (specialise_1 y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 hH).1

private def exists_polynomial_gl_curve_of_nilpotent (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem nat_abs_coeff_le_of_unit_torus_bound {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded_1 g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem finite_bounded_polynomials (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | Bounded_1 g H}.Finite ∧
      {H : MvPolynomial σ ℤ | Bounded_1 g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (exists_polynomial_gl_curve_of_nilpotent g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | Bounded_1 g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (exists_polynomial_gl_curve_of_nilpotent g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast nat_abs_coeff_le_of_unit_torus_bound hH (exists_polynomial_gl_curve_of_nilpotent g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | Bounded_1 g H} := by
    intro H hH H' h_le_7456 h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : exists_polynomial_gl_curve_of_nilpotent g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [exists_polynomial_gl_curve_of_nilpotent]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, Bounded_1 g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (bombieri_lang_height_conjecture_1.support_coord_le_total_degree P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' h_le_7456]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem finite_card_bound_algebraic_elements (E : FinitelyIndexedField) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | Alg_102 g E.y f}.Finite ∧ {f | Alg_102 g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := finite_bounded_polynomials (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (specialise_1 E.y H).roots.toFinset
  have sub : {f | Alg_102 g E.y f} ⊆ R := by
    rintro f ⟨H, h_ne_zero_173, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (specialise_ne_zero E.indep h_ne_zero_173)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, eval_specialise]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | Alg_102 g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (specialise_1 E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_degree_specialise_le E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem period_series_relation {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
  have def_101 : 1 ≤ G^[1] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.two_pow_succ_le_of_scale_separation l1
  have ad_cube_apply_eq_ad_apply : 2 * 2 ^ g ≤ G^[3] g := hG.mat_101 t2 p2
  have le_one_sub_inv_mul : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.lev_100 ad_cube_apply_eq_ad_apply (hG.up def_101 (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.lev_100 l1 def_101
  have definable_exists_finite_coefficient_data : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.pow_le_span_bounded_monomials s2 s2) (by norm_num)
  exact hG.mat_101 (hG.pow_le_span_bounded_monomials le_one_sub_inv_mul definable_exists_finite_coefficient_data) (hG.le_iterate_of_growth 5 g)

theorem arithmetic_field_condition_holds_1 : arithmetic_field_condition_3 := fun _ _ hL E g hτ =>
  ⟨(finite_card_bound_algebraic_elements E g hτ).1, (finite_card_bound_algebraic_elements E g hτ).2.trans (hL.le (period_series_relation hL.1 g) (by norm_num))⟩

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
