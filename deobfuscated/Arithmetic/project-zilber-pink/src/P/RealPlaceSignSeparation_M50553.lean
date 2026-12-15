import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

open scoped ComplexOrder

noncomputable section

private lemma prod_eq_fixed_prod_mul_pos {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ι)
    (hc : ∀ i, c (c i) = i) (f : ι → ℂ) (hf : ∀ i, f (c i) = (starRingEnd ℂ) (f i))
    (h0 : ∀ i, f i ≠ 0) :
    ∃ P : ℂ, 0 < P ∧ ∏ i, f i = (∏ i ∈ Finset.univ.filter (fun i => c i = i), f i) * P := by
  let e := Fintype.equivFin ι
  have hC : ∏ i ∈ (Finset.univ.filter (fun i => ¬ c i = i)).filter (fun i => ¬ e i < e (c i)), f i
      = ∏ i ∈ (Finset.univ.filter (fun i => ¬ c i = i)).filter (fun i => e i < e (c i)),
          f (c i) := by
    refine Finset.prod_nbij' c c ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨fun h => hi.1 (by rw [← h, hc]), ?_⟩
      rw [hc]
      have eva_108 : e i ≠ e (c i) := fun h => hi.1 (e.injective h).symm
      exact lt_of_le_of_ne (not_lt.mp hi.2) (Ne.symm eva_108)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨fun h => hi.1 (by rw [← h, hc]), ?_⟩
      rw [hc]
      exact not_lt.mpr hi.2.le
    · intro i _
      exact hc i
    · intro i _
      exact hc i
    · intro i _
      rw [hc]
  refine ⟨∏ i ∈ (Finset.univ.filter (fun i => ¬ c i = i)).filter (fun i => e i < e (c i)),
    (f i * f (c i)), Finset.prod_pos fun i _ => ?_, ?_⟩
  · rw [hf, Complex.mul_conj']
    exact pow_pos (Complex.zero_lt_real.mpr (norm_pos_iff.mpr (h0 i))) 2
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => c i = i) f]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun i => ¬ c i = i))
      (fun i => e i < e (c i)) f]
    rw [hC, ← Finset.prod_mul_distrib]

theorem real_place_sign_separation {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {x : E} (hx : x ≠ 0) (w₀ : InfinitePlace E) (hw₀ : w₀.IsReal)
    (hneg : embedding_of_isReal hw₀ x < 0)
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, w ≠ w₀ → 0 < embedding_of_isReal hw x)
    (v : InfinitePlace K) (wed_100 : v.IsReal) :
    (w₀.comap (algebraMap K E) = v → embedding_of_isReal wed_100 (Algebra.norm K x) < 0) ∧
      (w₀.comap (algebraMap K E) ≠ v → 0 < embedding_of_isReal wed_100 (Algebra.norm K x)) := by
  classical
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  have h_mem_2323 : ComplexEmbedding.IsReal v.embedding := isReal_iff.mp wed_100
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have key := Algebra.norm_eq_prod_embeddings K ℂ x
  have hN : ((embedding_of_isReal wed_100 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : E →ₐ[K] ℂ, σ x := by
    rw [embedding_of_isReal_apply, ← key]
    rfl
  let c : (E →ₐ[K] ℂ) → (E →ₐ[K] ℂ) := fun σ =>
    { (starRingEnd ℂ).comp σ.toRingHom with
      commutes' := fun a => by
        change (starRingEnd ℂ) (σ (algebraMap K E a)) = v.embedding a
        rw [σ.commutes]
        change (starRingEnd ℂ) (v.embedding a) = v.embedding a
        rw [← h_mem_2323.coe_embedding_apply, Complex.conj_ofReal] }
  have hcx : ∀ σ : E →ₐ[K] ℂ, ∀ y : E, c σ y = (starRingEnd ℂ) (σ y) := fun _ _ => rfl
  obtain ⟨P, hP, height_bound_prod⟩ := prod_eq_fixed_prod_mul_pos c (fun σ => by ext y; rw [hcx, hcx, Complex.conj_conj])
    (fun σ => σ x) (fun σ => hcx σ x) (fun σ => (map_ne_zero σ).mpr hx)
  have h_loc_923 : ∀ σ : E →ₐ[K] ℂ, c σ = σ → ComplexEmbedding.IsReal σ.toRingHom := by
    intro σ hσ
    rw [ComplexEmbedding.isReal_iff]
    ext y
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact (hcx σ y).symm.trans (by rw [hσ]; rfl)
  have hcomap : ∀ σ : E →ₐ[K] ℂ, (mk σ.toRingHom).comap (algebraMap K E) = v := by
    intro σ
    rw [comap_mk]
    have h : σ.toRingHom.comp (algebraMap K E) = v.embedding := by
      ext a
      exact σ.commutes a
    rw [h, mk_embedding]
  have h_loc_10238 : ∀ σ : E →ₐ[K] ℂ, c σ = σ → mk σ.toRingHom ≠ w₀ → 0 < σ x := by
    intro σ hσ eva_108
    have hφ := h_loc_923 σ hσ
    have hw : (mk σ.toRingHom).IsReal := isReal_mk_iff.mpr hφ
    have h := hpos _ hw eva_108
    rw [← Complex.zero_lt_real, embedding_of_isReal_apply, embedding_mk_eq_of_isReal hφ] at h
    exact h
  rw [height_bound_prod] at hN
  constructor
  · intro height_cons_one_le_sum
    have h_loc_8699 : ComplexEmbedding.IsReal w₀.embedding := isReal_iff.mp hw₀
    have hres : w₀.embedding.comp (algebraMap K E) = v.embedding := by
      have h1 : mk (w₀.embedding.comp (algebraMap K E)) = v := by
        rw [← comap_mk, mk_embedding, height_cons_one_le_sum]
      rw [← h1, embedding_mk_eq_of_isReal (h_loc_8699.comp _)]
    let σ₀ : E →ₐ[K] ℂ :=
      { w₀.embedding with
        commutes' := fun a => by
          change w₀.embedding (algebraMap K E a) = v.embedding a
          rw [← hres]
          rfl }
    have h_ne_zero_819 : ∀ y : E, σ₀ y = w₀.embedding y := fun _ => rfl
    have h_loc_17744 : c σ₀ = σ₀ := by
      ext y
      rw [hcx, h_ne_zero_819, ← ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.isReal_iff.mp h_loc_8699]
    have hmem : σ₀ ∈ Finset.univ.filter (fun σ => c σ = σ) := by
      simp [h_loc_17744]
    rw [← Finset.mul_prod_erase _ _ hmem] at hN
    have h_gt_3 : σ₀ x < 0 := by
      rw [h_ne_zero_819]
      have h := hneg
      rw [← Complex.real_lt_real, embedding_of_isReal_apply, Complex.ofReal_zero] at h
      exact h
    have h_mem_588 : 0 < ∏ σ ∈ (Finset.univ.filter (fun σ => c σ = σ)).erase σ₀, σ x := by
      refine Finset.prod_pos fun σ hσ => ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hσ
      refine h_loc_10238 σ hσ.2.2 fun uniform_intermediate_valuation_condition_1 => hσ.1 ?_
      have h_le_3028 : mk σ.toRingHom = mk σ₀.toRingHom := by
        rw [uniform_intermediate_valuation_condition_1]
        exact (mk_embedding w₀).symm
      rcases mk_eq_iff.mp h_le_3028 with h | h
      · exact AlgHom.coe_ringHom_injective h
      · rw [ComplexEmbedding.isReal_iff.mp (h_loc_923 σ hσ.2.2)] at h
        exact AlgHom.coe_ringHom_injective h
    have hlt : ((embedding_of_isReal wed_100 (Algebra.norm K x) : ℝ) : ℂ) < ((0 : ℝ) : ℂ) := by
      rw [hN, Complex.ofReal_zero]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h_gt_3 h_mem_588) hP
    exact Complex.real_lt_real.mp hlt
  · intro height_cons_one_le_sum
    rw [← Complex.zero_lt_real, hN]
    refine mul_pos (Finset.prod_pos fun σ hσ => ?_) hP
    rw [Finset.mem_filter] at hσ
    refine h_loc_10238 σ hσ.2 fun uniform_intermediate_valuation_condition_1 => height_cons_one_le_sum ?_
    rw [← uniform_intermediate_valuation_condition_1]
    exact hcomap σ

private lemma norm_mod_eq_one_of_congruent {E : Type} [Field E] [NumberField E] {Q : ℕ} {b : 𝓞 E}
    (hb1 : b - 1 ∈ Ideal.span {(Q : 𝓞 E)}) : ((Algebra.norm ℤ b : ℤ) : ZMod Q) = 1 := by
  classical
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hb1
  have hb' : b = 1 + Q • t := by
    rw [nsmul_eq_mul]
    linear_combination -ht
  rw [Algebra.norm_eq_matrix_det (RingOfIntegers.basis E), hb', map_add, map_one, map_nsmul]
  have h := RingHom.map_det (Int.castRingHom (ZMod Q))
    (1 + Q • Algebra.leftMulMatrix (RingOfIntegers.basis E) t)
  rw [Int.coe_castRingHom] at h
  refine h.trans ?_
  rw [map_add, map_one, map_nsmul]
  have h0 : Q • (Int.castRingHom (ZMod Q)).mapMatrix
      (Algebra.leftMulMatrix (RingOfIntegers.basis E) t) = 0 := by
    ext i j
    simp [nsmul_eq_mul]
  rw [h0, add_zero, Matrix.det_one]

theorem single_negative_place_congruence {E : Type} [Field E] [NumberField E] {Q : ℕ} {γ : 𝓞 E}
    (hγ : γ ≠ 0) (h_loc_14981 : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)}) (w₀ : InfinitePlace E) (hw₀ : w₀.IsReal)
    (hneg : embedding_of_isReal hw₀ (γ : E) < 0)
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, w ≠ w₀ → 0 < embedding_of_isReal hw (γ : E)) :
    ((Ideal.absNorm (Ideal.span {γ}) : ℕ) : ZMod Q) = -1 := by
  have h1 := norm_mod_eq_one_of_congruent (E := E) h_loc_14981
  have h2 : Algebra.norm ℤ γ < 0 := by
    have h_ne_zero_669 : (γ : E) ≠ 0 := by
      intro h; exact hγ (RingOfIntegers.coe_eq_zero_iff.mp h)
    have hq := (real_place_sign_separation (K := ℚ) h_ne_zero_669 w₀ hw₀ hneg hpos Rat.infinitePlace
      Rat.isReal_infinitePlace).1 (Subsingleton.elim _ _)
    rw [← Algebra.coe_norm_int, map_intCast] at hq
    exact_mod_cast hq
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h2.le,
    Int.cast_neg, h1]

end

end two_operator_vanishing_principle

end Deduction_1
