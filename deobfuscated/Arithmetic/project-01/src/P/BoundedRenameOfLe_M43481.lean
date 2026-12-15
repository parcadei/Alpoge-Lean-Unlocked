module

public import P.ExistsSectionDerivativeMatrix_M93135

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1

private def option_erase_equiv {ι : Type} [DecidableEq ι] (T : Finset ι) {i : ι} (hi : i ∈ T) :
    Option (T.erase i) ≃ T where
  toFun o := o.elim ⟨i, hi⟩ fun l => ⟨l, Finset.mem_of_mem_erase l.2⟩
  invFun l := if h : l.1 = i then none else some ⟨l, Finset.mem_erase.2 ⟨h, l.2⟩⟩
  left_inv o := by
    rcases o with _ | ⟨l, hl⟩
    · simp
    · simp [Finset.ne_of_mem_erase hl]
  right_inv l := by
    by_cases h : l.1 = i
    · simp [h, Subtype.ext_iff]
    · simp [h]

private theorem bounded_rename_of_le {σ σ' : Type} {g : ℕ} {f : σ → σ'} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem height_bound_option_equiv_left_1 {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : Bounded_1 g P) : height_polynomial_bound g (optionEquivLeft ℤ σ P) := by
  classical
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := P) (i := k)).trans hP.1, ?_⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hP.1
  · set c := (optionEquivLeft ℤ σ P).coeff k
    have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k := fun a b h =>
      Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (some x)
    calc ∑ d ∈ c.support, (c.coeff d).natAbs
        = ∑ d ∈ c.support.image fun d => d.optionElim k, (P.coeff d).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => hinj h]
          exact Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
      _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
          refine Finset.sum_le_sum_of_subset fun d hd => ?_
          obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
          exact (mem_support_coeff_optionEquivLeft ℤ).1 hd'
      _ ≤ 2 ^ g := hP.2

private theorem eval_nested_option_equiv {σ R : Type} [CommRing R] (w : σ → R) (x : R)
    (P : MvPolynomial (Option σ) ℤ) :
    eval_nested_polynomial w x (optionEquivLeft ℤ σ P) = aeval (fun o => o.elim x w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval_nested_polynomial, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => simp only [eval_nested_polynomial, map_add, Polynomial.eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    simp only [eval_nested_polynomial, map_mul, Polynomial.eval₂_mul] at hp ⊢
    rw [hp]
    rcases o with _ | s <;> simp

private theorem weighted_scalar_condition.mixed_weight_reindex {τ τ' R : Type} [CommRing R] {g : ℕ} {f : τ → τ'}
    (hf : Function.Injective f) {w : τ' → R} {x : R} (h : weighted_scalar_condition g (w ∘ f) x) :
    weighted_scalar_condition g w x := by
  obtain ⟨ν, ⟨hd, hb⟩, ⟨k, hk⟩, h0⟩ := h
  refine ⟨ν.map (rename f).toRingHom, ⟨Polynomial.natDegree_map_le.trans hd, fun j => ?_⟩,
    ⟨k, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]
    exact bounded_rename_of_le hf (hb j)
  · rwa [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  · rw [eval_nested_polynomial, Polynomial.eval₂_map, ← h0, eval_nested_polynomial]
    congr 1
    exact RingHom.ext fun p => aeval_rename f w p

theorem finite_field_principle : multivariate_polynomial_condition := by
  intro ι F _ _ _ g T t hT
  induction T using Finset.strongInduction with
  | H T ih =>
  obtain ⟨H, hH, hb, h0⟩ := hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h0
    exact absurd (by rw [eq_C_of_isEmpty H, h0, map_zero]) hH
  set e := option_erase_equiv T hi
  set ν := optionEquivLeft ℤ _ (rename e.symm H)
  have h_loc_16993 : height_polynomial_bound g ν := height_bound_option_equiv_left_1 (bounded_rename_of_le e.symm.injective hb)
  have hν : eval_nested_polynomial (fun l : T.erase i => t l) (t i) ν = 0 := by
    rw [eval_nested_option_equiv, aeval_rename, ← h0]
    congr 2
    funext l
    by_cases h : l.1 = i <;> simp [e, option_erase_equiv, h]
  by_cases hk : ∃ k, aeval (fun l : T.erase i => t l) (ν.coeff k) ≠ 0
  · exact ⟨i, hi, ν, h_loc_16993, hk, hν⟩
  push Not at hk
  obtain ⟨k, matrix_comparison_of_local_data⟩ : ∃ k, ν.coeff k ≠ 0 := by
    by_contra! h
    have h_loc_5653 : ν = 0 := Polynomial.ext fun k => by rw [h, Polynomial.coeff_zero]
    exact hH (rename_injective _ e.symm.injective
      ((optionEquivLeft ℤ _).injective (h_loc_5653.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  obtain ⟨j, hj, scaled_root_bound⟩ := ih _ (Finset.erase_ssubset hi) ⟨ν.coeff k, matrix_comparison_of_local_data, h_loc_16993.2 k, hk k⟩
  refine ⟨j, Finset.mem_of_mem_erase hj, weighted_scalar_condition.mixed_weight_reindex
    (f := fun l : (T.erase i).erase j => (⟨l, Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase l.2,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase l.2)⟩⟩ : T.erase j))
    (fun a b h => Subtype.ext (congrArg Subtype.val h :)) scaled_root_bound⟩

end w_arith.scalar_extension_condition_1.EffectiveForm_1
