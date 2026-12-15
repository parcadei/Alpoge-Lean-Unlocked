module
public import P.WittCoordinateRelations_M53833
public import P.FieldLinearIndependenceResult_M69908
public import P.ClosedCoefficientsInTower_M41700
public import P.OpenFlagRestrictionOfCompositum_M95686

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal

namespace FreeRing

theorem valuation_le_one_of_monic_1 {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0) {p : Polynomial K}
    (hp : p.Monic) (hc : ∀ i, v (algebraMap K L (p.coeff i)) ≤ 1) {y : L} (hy : Polynomial.aeval y p = 0) :
    v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : (0 : ℝ≥0) < v y := lt_trans zero_lt_one h
  rw [hp.as_sum] at hy
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hy
  have heq := eq_neg_of_add_eq_zero_left hy
  have hlt : v (∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hy0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc v (algebraMap K L (p.coeff i)) * v y ^ i ≤ 1 * v y ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v y ^ i := one_mul _
      _ < v y ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have h2 := congrArg v heq
  rw [map_pow, Valuation.map_neg] at h2
  rw [← h2] at hlt
  exact lt_irrefl _ hlt

theorem clear_denominator_subring_closure {Ω : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (S : Set Ω)
    (hS : ∀ s ∈ S, ∃ β ∈ R, w β = 1 ∧ s * β ∈ R) : ∀ x ∈ Subring.closure S, ∃ β ∈ R, w β = 1 ∧ x * β ∈ R := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨1, R.one_mem, map_one w, by simpa using R.zero_mem⟩
  | one => exact ⟨1, R.one_mem, map_one w, by simpa using R.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, h_loc_21954, h_loc_8422⟩ := hx
    obtain ⟨γ, hγ, h_loc_14456, h_le_1642⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, h_loc_21954, h_loc_14456, one_mul], ?_⟩
    rw [show (x + y) * (β * γ) = x * β * γ + y * γ * β by ring]
    exact R.add_mem (R.mul_mem h_loc_8422 hγ) (R.mul_mem h_le_1642 hβ)
  | neg x _ hx =>
    obtain ⟨β, hβ, h_loc_21954, h_loc_8422⟩ := hx
    exact ⟨β, hβ, h_loc_21954, by rw [neg_mul]; exact R.neg_mem h_loc_8422⟩
  | mul x y _ _ hx hy =>
    obtain ⟨β, hβ, h_loc_21954, h_loc_8422⟩ := hx
    obtain ⟨γ, hγ, h_loc_14456, h_le_1642⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, h_loc_21954, h_loc_14456, one_mul], ?_⟩
    rw [show x * y * (β * γ) = x * β * (y * γ) by ring]
    exact R.mul_mem h_loc_8422 h_le_1642

theorem coeff_le_support_sup {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0) (P : MvPolynomial (Fin g) E)
    (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ P.support.sup fun d => u (P.coeff d) := by
  classical
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem exists_valuation_ring_fraction {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} (u : Valuation E ℝ≥0)
    (v : Valuation F ℝ≥0) (T : Fin g → F) (hG : IntegralValuationPresentation u v T) (htop : IntermediateField.adjoin E (Set.range T) = ⊤)
    (x : F) (hx : v x ≤ 1) : ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T B) = 1 ∧ x * MvPolynomial.aeval T B = MvPolynomial.aeval T A := by
  classical
  have hx' : x ∈ IntermediateField.adjoin E (Set.range T) := htop ▸ IntermediateField.mem_top
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  change v (MvPolynomial.aeval T P / MvPolynomial.aeval T Q) ≤ 1 at hx
  change ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
    v (MvPolynomial.aeval T B) = 1 ∧
      MvPolynomial.aeval T P / MvPolynomial.aeval T Q * MvPolynomial.aeval T B = MvPolynomial.aeval T A
  by_cases hQ : MvPolynomial.aeval T Q = 0
  · refine ⟨0, 1, fun d => ⟨by simp, ?_⟩, by simp, by simp [hQ]⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have h_ne_zero_368 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.2 h_ne_zero_368)
    fun d => u (Q.coeff d)
  set c := Q.coeff d₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have h_loc_18550 : v (MvPolynomial.aeval T Q) = u c := by rw [hG Q, hmax]
  have hvc : ∀ e : E, v (algebraMap E F e) = u e := fun e => by
    by_cases he : e = 0
    · simp [he]
    have := hG (MvPolynomial.C e)
    rw [MvPolynomial.aeval_C, MvPolynomial.support_C, if_neg he] at this
    simpa using this
  have huc : u c ≠ 0 := by rw [← h_loc_18550]; exact (Valuation.ne_zero_iff v).2 hQ
  refine ⟨MvPolynomial.C c⁻¹ * P, MvPolynomial.C c⁻¹ * Q, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hA : v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
      rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀]
      rw [map_div₀, h_loc_18550] at hx
      rwa [div_eq_inv_mul] at hx
    exact (coeff_le_support_sup u _ d).trans ((hG _).symm.le.trans hA)
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    calc (u c)⁻¹ * u (Q.coeff d) ≤ (u c)⁻¹ * u c := by gcongr; exact (coeff_le_support_sup u Q d).trans hmax.le
      _ = 1 := inv_mul_cancel₀ huc
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀, h_loc_18550, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, mul_comm (algebraMap E F c⁻¹), ← mul_assoc,
      div_mul_cancel₀ _ hQ, mul_comm]

end FreeRing

open FreeRing in
public theorem restricted_valuation_ring_property : ring_condition_2 := by
  classical
  intro hF h_loc_3017 local_measure_eq F E Ω _ _ _ _ _ _ a b s w hW g hP ⟨T, hT⟩ h_loc_18598
  obtain ⟨y, hy⟩ := hT.etale
  have h_loc_18737 := (local_measure_eq F E Ω a b s w hW h_loc_18598).2.1 g T hT.pow_dvd_of_mem_sup_span
  set K₀ : IntermediateField base_field F := IntermediateField.adjoin base_field (Set.range T) with hK₀
  set E' : IntermediateField base_field Ω := IntermediateField.adjoin base_field (Set.range b ∪ a '' (K₀ : Set F)) with hle_121
  have h_loc_16184 : ∀ e, b e ∈ E' := fun e => IntermediateField.subset_adjoin _ _ (Or.inl ⟨e, rfl⟩)
  have h_mem_2379 : ∀ k : K₀, a k ∈ E' := fun k => IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : E →+* E' := (b : E →+* Ω).codRestrict E' h_loc_16184
  letI : Algebra E E' := j₁.toAlgebra
  haveI : IsScalarTower base_field E E' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap base_field Ω c = b (algebraMap base_field E c)
    exact (b.commutes c).symm)
  have adj_101 : ∀ i, T i ∈ K₀ := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E' := fun i => ⟨a (T i), h_mem_2379 ⟨T i, adj_101 i⟩⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ P : MvPolynomial (Fin g) E, algebraMap E' Ω (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have h_loc_5469 : ∀ P : MvPolynomial (Fin g) E,
      w (∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i) =
        P.support.sup fun d => map_of_equiv_add_smul w b (P.coeff d) := by
    intro P
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have h := h_loc_18737 P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at h
    exact h
  have hG' : IntegralValuationPresentation (map_of_equiv_add_smul w b) (w.comap (algebraMap E' Ω)) T' := fun P => by
    rw [Valuation.comap_apply, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact h_loc_5469 P
  have htop : IntermediateField.adjoin E (Set.range T') = ⊤ := by
    let Q : IntermediateField base_field Ω :=
      ((IntermediateField.adjoin E (Set.range T')).restrictScalars base_field).map E'.val
    have h_mem_229 : ∀ i, a (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars base_field).2 (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩), rfl⟩
    have h_le_5106 : K₀.map a ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h_mem_229 i)
    have h_le_784 : E' ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨e, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap E E' e,
          (IntermediateField.mem_restrictScalars base_field).2 ((IntermediateField.adjoin E (Set.range T')).algebraMap_mem e),
          rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact h_le_5106 ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, h_loc_1208⟩ := (IntermediateField.mem_map _).1 (h_le_784 e.2)
    have h_loc_11128 : m = e := Subtype.ext h_loc_1208
    rw [← h_loc_11128]
    exact (IntermediateField.mem_restrictScalars base_field).1 hm
  let augmented_witt_coordinate : K₀ →+* E' := ((a : F →+* Ω).comp (algebraMap K₀ F)).codRestrict E' h_mem_2379
  letI : Algebra K₀ E' := augmented_witt_coordinate.toAlgebra
  have hb : ∀ k, algebraMap E' Ω (augmented_witt_coordinate k) = a k := fun k => rfl
  have hb' : ∀ k, ((augmented_witt_coordinate k : E') : Ω) = a k := fun k => rfl
  have hP' := intermediate_field_valuation_condition_16.field_linear_independence_result _ _ _ _ _ _ _ _ hP
  have hcomp : IsCompositum_1 (algebraMap K₀ F) (algebraMap K₀ E') (a : F →+* Ω) (algebraMap E' Ω) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (a : F →+* Ω).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := intermediate_field_valuation_condition_16.linear_independence_of_adjoin_in_tower base_field E F Ω b a K₀ hP' n (fun j => algebraMap E' Ω (x j))
        (fun j => (x j).2)
        (fun c hc => funext fun j => hx c ((algebraMap E' Ω).injective (by
          rw [map_sum, map_zero]
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hb, hb'] using hc)) j)
      intro f hf
      exact congrFun (key f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hf))
    · rw [eq_top_iff, ← hP.2.2]
      refine Subfield.closure_mono (Set.union_subset ?_ ?_)
      · rintro _ ⟨e, rfl⟩
        exact Or.inr ⟨j₁ e, rfl⟩
      · rintro _ ⟨f, rfl⟩
        exact Or.inl ⟨f, rfl⟩
  have h_loc_18099 : OpenFlagRestriction E' w (a y) := intermediate_field_valuation_condition_16.open_flag_restriction_of_compositum K₀ F E' Ω a (map_of_equiv_add_smul w a) w y hcomp (fun _ => rfl) hy
  refine ⟨fun x _ hx => ?_, fun mat_106 => ?_⟩
  · set R : Subring Ω := Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1})
    have exists_mvpolynomial_of_bivariate : ∀ P : MvPolynomial (Fin g) E, (∀ d, map_of_equiv_add_smul w b (P.coeff d) ≤ 1) →
        algebraMap E' Ω (MvPolynomial.aeval T' P) ∈ R := by
      intro P hP
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      refine R.sum_mem fun d _ => R.mul_mem (Subring.subset_closure (Or.inr ⟨P.coeff d, hP d, rfl⟩)) ?_
      exact R.prod_mem fun i _ => R.pow_mem (Subring.subset_closure (Or.inl ⟨T i, hT.frame.mem i, rfl⟩)) _
    have hyv : w (a y) ≤ 1 := valuation_le_one_of_monic_1 (map_of_equiv_add_smul w a) (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    have hgen : ∀ z ∈ insert (a y) {z ∈ Set.range (algebraMap E' Ω) | w z ≤ 1}, ∃ β ∈ R, w β = 1 ∧ z * β ∈ R := by
      rintro z (rfl | ⟨⟨e, rfl⟩, he⟩)
      · exact ⟨1, R.one_mem, map_one w, by rw [mul_one]; exact Subring.subset_closure (Or.inl ⟨y, hyv, rfl⟩)⟩
      · obtain ⟨A, B, hAB, hB1, heq⟩ := exists_valuation_ring_fraction (map_of_equiv_add_smul w b) (w.comap (algebraMap E' Ω)) T' hG' htop e he
        refine ⟨_, exists_mvpolynomial_of_bivariate B fun d => (hAB d).2, hB1, ?_⟩
        rw [← map_mul, heq]
        exact exists_mvpolynomial_of_bivariate A fun d => (hAB d).1
    obtain ⟨α, hα, β, hβ, h_loc_21954, h_loc_8422⟩ := h_loc_3017 E' Ω w (a y) h_loc_18099 x hx
    obtain ⟨β₁, hβ₁, h_arg_11602, h_arg_9128⟩ := clear_denominator_subring_closure w R _ hgen α hα
    obtain ⟨β₂, h_loc_19997, h_arg_8106, h_arg_10586⟩ := clear_denominator_subring_closure w R _ hgen β hβ
    refine ⟨α * β₁ * β₂, R.mul_mem h_arg_9128 h_loc_19997, β * β₂ * β₁, R.mul_mem h_arg_10586 hβ₁, ?_, ?_⟩
    · rw [map_mul, map_mul, h_loc_21954, h_arg_11602, h_arg_8106, one_mul, one_mul]
    · rw [← h_loc_8422]
      ring
  · have h_loc_7162 := (hF.dual_intermediate_valuation E E' g T' s (map_of_equiv_add_smul w b) (w.comap (algebraMap E' Ω)) mat_106 htop hG').1
    exact (hF.dual_valuation_property E' Ω s w (a y) h_loc_7162 h_loc_18099).1

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
