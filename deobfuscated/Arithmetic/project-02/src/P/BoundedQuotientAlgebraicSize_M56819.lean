module
public import P.InvariantSiegelFamily_M34407
public import P.FieldValuedPoint_M53298
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.EffectiveForm_1.IntermediateFieldPolynomials
open MvPolynomial w_arith.V.EffectiveForm_1

theorem bounded_sum_of_variable_products {σ ι : Type} (s : Finset ι) (a b : ι → σ) :
    Bounded_1 (s.card + 2) (∑ i ∈ s, X (a i) * X (b i) : MvPolynomial σ ℤ) := by
  exact (Bounded_1.pol_100 s _ fun i _ => (degree_coeff_bound_variable (a i)).mul (degree_coeff_bound_variable (b i))).mono (by omega)

private theorem coeff_option_equiv_right {σ : Type} (H : MvPolynomial (Option σ) ℤ)
    (β : σ →₀ ℕ) (k : ℕ) :
    ((optionEquivRight ℤ σ H).coeff β).coeff k = H.coeff (β.optionElim k) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm' : optionEquivRight ℤ σ (monomial m c) =
        monomial m.some (Polynomial.monomial (m none) c) := by
      rw [optionEquivRight_apply, aeval_monomial,
        Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [mul_assoc]
    rw [hm', coeff_monomial, coeff_monomial]
    by_cases hm : m = β.optionElim k
    · subst hm
      simp [Finsupp.some_optionElim]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
      split_ifs with hsome
      · rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr fun hk => absurd hk ?_]
        intro hk
        exact hm (by rw [← hsome, ← hk, Finsupp.optionElim_some])
      · rfl
  | add p q hp hq =>
    rw [show (p + q).coeff (β.optionElim k) = p.coeff (β.optionElim k) + q.coeff (β.optionElim k)
      by simp, ← hp, ← hq]
    simp

private theorem aeval_option_equiv_right {K τ : Type} [Field K] [CharZero K]
    (L : IntermediateField ℚ K) (a : L) (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    aeval y (map (Polynomial.aeval a).toRingHom (optionEquivRight ℤ τ H)) =
      aeval (fun o : Option τ => o.elim (a : K) y) H := by
  induction H using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul]
    congr 1
    cases o <;> simp

theorem exists_bounded_annihilating_polynomial {K τ : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K} (ha : Alg_102 g y a)
    (halg : IsAlgebraic ℚ a) :
    ∃ p : MvPolynomial Unit ℤ, p ≠ 0 ∧ Bounded_1 g p ∧ aeval (fun _ => a) p = 0 := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := ha
  set L := algebraicClosure ℚ K
  have h_ne_zero_72 : a ∈ L := mem_algebraicClosure_iff.mpr halg
  have hyL : AlgebraicIndependent L y := hy.extendScalars L
  set H' := optionEquivRight ℤ τ H
  have hQ : map (Polynomial.aeval (⟨a, h_ne_zero_72⟩ : L)).toRingHom H' = 0 := by
    refine (injective_iff_map_eq_zero (aeval (R := L) y)).mp hyL _ ?_
    rw [aeval_option_equiv_right]
    exact hH
  obtain ⟨β, hβ⟩ := ne_zero_iff.mp ((map_ne_zero_iff _ (optionEquivRight ℤ τ).injective).mpr h_ne_zero_173)
  set h := H'.coeff β
  have hh : Polynomial.aeval (⟨a, h_ne_zero_72⟩ : L) h = 0 := by
    have := congrArg (fun P => P.coeff β) hQ
    rw [coeff_map] at this
    simpa using this
  set p := (uniqueAlgEquiv ℤ Unit).symm h
  have hp : ∀ d, p.coeff d = H.coeff (β.optionElim (d ())) := fun d => by
    rw [coeff_uniqueAlgEquiv_symm, coeff_option_equiv_right]
  have hsupp : ∀ d ∈ p.support, β.optionElim (d ()) ∈ H.support := fun d hd => by
    rw [MvPolynomial.mem_support_iff, ← hp]
    exact MvPolynomial.mem_support_iff.mp hd
  refine ⟨p, (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).symm.injective).mpr hβ, ⟨?_, ?_⟩, ?_⟩
  · refine Finset.sup_le fun d hd => ?_
    refine le_trans ?_ ((le_totalDegree (hsupp d hd)).trans h_loc_24104.1)
    have exists_weighted_homogeneous_monic_relation := Finsupp.le_degree none (β.optionElim (d ()))
    rw [Finsupp.optionElim_apply_none] at exists_weighted_homogeneous_monic_relation
    refine le_trans (le_of_eq ?_) exists_weighted_homogeneous_monic_relation
    simp [Finsupp.sum_fintype]
  · have hinj : Set.InjOn (fun d : Unit →₀ ℕ => β.optionElim (d ())) p.support :=
      fun d _ d' _ h_diff_20 => by
        have hnone := congrArg (fun f => f none) h_diff_20
        simp only [Finsupp.optionElim_apply_none] at hnone
        ext
        exact hnone
    calc ∑ d ∈ p.support, (p.coeff d).natAbs
        = ∑ d ∈ p.support, (H.coeff (β.optionElim (d ()))).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [hp]
      _ = ∑ x ∈ p.support.image fun d : Unit →₀ ℕ => β.optionElim (d ()), (H.coeff x).natAbs :=
          (Finset.sum_image (f := fun x => (H.coeff x).natAbs) hinj).symm
      _ ≤ ∑ x ∈ H.support, (H.coeff x).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hsupp)
      _ ≤ 2 ^ g := h_loc_24104.2
  · have key : (Polynomial.aeval a).comp (uniqueAlgEquiv ℤ Unit).toAlgHom =
        aeval fun _ : Unit => a :=
      MvPolynomial.algHom_ext fun _ => by simp
    rw [← key]
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [show ((uniqueAlgEquiv ℤ Unit : MvPolynomial Unit ℤ →ₐ[ℤ] Polynomial ℤ))
        ((uniqueAlgEquiv ℤ Unit).symm h) = h
      from (uniqueAlgEquiv ℤ Unit).apply_symm_apply h]
    have := Polynomial.aeval_algebraMap_apply K (⟨a, h_ne_zero_72⟩ : L) h
    rw [hh, map_zero] at this
    exact this

theorem alg_of_size_of_zero_or_one {τ K : Type} [Field K] (y : τ → K) {x : K}
    (hx : x = 0 ∨ x = 1) : Alg_102 2 y x := by
  refine ⟨X none * X none - X none, fun h => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h2 := congrArg (eval fun _ => (2 : ℤ)) h
    norm_num at h2
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp
  · change coefficient_height _ ≤ _
    rw [sub_eq_add_neg]
    refine (coefficient_height_add_le _ _).trans ?_
    rw [coefficient_height_neg, X, monomial_mul_monomial, coefficient_height_monomial_le, coefficient_height_monomial_le]
    norm_num
  · rcases hx with rfl | rfl <;> simp

theorem bounded_quotient_algebraic_size {G : ℕ → ℕ} (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) {g : ℕ} (hg : 1 ≤ g) {u v : E.K}
    (hu : Alg_102 g E.y u) (wed_100 : Alg_102 g E.y v) (height_cons_one_le_sum : v ≠ 0) :
    Alg_102 (G g) E.y (u / v) := by
  refine (h_loc_23921.2.1 E g (Fin 2)).1 ![u, v] _ (fun j => by fin_cases j <;> assumption)
    ⟨X 0, X 1, Bounded_1.mono hg (degree_coeff_bound_variable _), Bounded_1.mono hg (degree_coeff_bound_variable _), by simpa using height_cons_one_le_sum, ?_⟩
  simp [mul_div_cancel₀ _ height_cons_one_le_sum]

theorem invariant_siegel_family_mono_1 {E : FinitelyIndexedField} {g g' : ℕ} {κ : Type} [Fintype κ] {w : κ → E.K} (hg : g ≤ g')
    (h : E.Inv_100 g w) : E.Inv_100 g' w :=
  ⟨h.1.trans hg, h.2.1.trans hg, fun l => Alg_102.mono hg (h.2.2 l)⟩

theorem log_product_le_of_power_comparison {X Y σ ζ ρ' Q : ℝ} {e N : ℕ} (hX : 0 < X) (hY : 0 < Y) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hrel : ρ' * (σ / ζ ^ e) * Y ^ N = X ^ N) (hρ : ρ' ≤ Q) :
    e * Real.log ζ + N * Real.log X - Real.log σ ≤ N * Real.log Y + Real.log Q := by
  have h_lt_505 : 0 < ρ' := by
    by_contra h
    have hle : ρ' * (σ / ζ ^ e) * Y ^ N ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)) (by positivity)
    rw [hrel] at hle
    exact absurd hle (not_le.mpr (pow_pos hX N))
  have hQ : 0 < Q := h_lt_505.trans_le hρ
  have key : X ^ N * ζ ^ e ≤ Q * Y ^ N * σ := by
    have heq : X ^ N * ζ ^ e = ρ' * Y ^ N * σ := by
      rw [← hrel]
      field_simp
    rw [heq]
    gcongr
  have exh_100 := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at exh_100
  simp only [Real.log_pow] at exh_100
  linarith

end Corollaries_1.GeneratedCotangent_1.EffectiveForm_1.IntermediateFieldPolynomials
