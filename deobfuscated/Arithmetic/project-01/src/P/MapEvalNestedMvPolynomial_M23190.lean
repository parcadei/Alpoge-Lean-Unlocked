module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.HeightZero_M11140

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)

namespace ArithmeticPolynomials_8

theorem eval_nested_algebra_map {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_nested_mv_polynomial, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_nested_mv_polynomial, subst] at hp ⊢ <;> rw [hp]

theorem nested_eval_zero_under_base_change {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : eval_nested_mv_polynomial (algebraMap ℚ K ∘ c) T f = 0) : eval_nested_mv_polynomial (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [eval_nested_algebra_map] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem nested_eval_zero_of_coeff_zero {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, eval_nested_mv_polynomial c t (P.coeff k) = 0) : eval_polynomial_mv_polynomial c t θ P = 0 := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem parametric_polynomial_presentation_criterion {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (stable_subspace_of_commuting_span : w_arith.V.ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) T ϑ W) (h_ne_zero_699 : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c) t θ W = 0) : eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have exi_115 : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), eval_polynomial_mv_polynomial c' t' θ' W = 0 →
      eval_polynomial_mv_polynomial c' t' θ' P = eval_polynomial_mv_polynomial c' t' θ' (P %ₘ W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := stable_subspace_of_commuting_span (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← exi_115 _ _ _ h_ne_zero_699]; exact hP)
  rw [exi_115 _ _ _ hθ]
  exact nested_eval_zero_of_coeff_zero _ _ _ _ fun k => nested_eval_zero_under_base_change c hT t (hR k)

theorem total_degree_subst_le_2 {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm

open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.intermediate_number_field_generator_bound in
theorem bounded_specialization_ne_zero {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : Bounded_1 N q)
    (hgen : eval_nested_mv_polynomial (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : eval_nested_mv_polynomial c t q = 0) :
    bounded_field_coordinates N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (total_degree_subst_le_2 c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [eval_nested_algebra_map, h, map_zero]
  · rw [coeff_subst_eq_aeval]
    refine hQ N ℚ γ c _ ⟨_, 1, bounded_split_coeff hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := eval_nested_algebra_map (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm

def cyc_100 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)

theorem cyclotomic_eval_eq_aeval {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : eval_polynomial_mv_polynomial c t θ B ≠ 0) :
    eval_polynomial_mv_polynomial c t θ (cyc_100 B A f) =
      eval_polynomial_mv_polynomial c t θ B ^ f.totalDegree * aeval (fun l => eval_polynomial_mv_polynomial c t θ (A l) / eval_polynomial_mv_polynomial c t θ B) f := by
  simp only [cyc_100, eval_polynomial_mv_polynomial, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [eval_polynomial_mv_polynomial] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring

theorem monic_system_specialization {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (h_loc_19482 : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (stable_subspace_of_commuting_span : w_arith.V.ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.W)
    (h_ne_zero_699 : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.W = 0)
    (hB : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.B ≠ 0)
    (hA : ∀ l, eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.B * x' l =
      eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.theta_value_entry_nonvanishing ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, eva_108⟩ := hreg
  have hBs : ∀ l, eval_polynomial_mv_polynomial (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    eva_108 l (by rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, h, div_zero])
  have hx' : (fun l => eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 (𝒮.A l) /
      eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 (cyc_100 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [cyclotomic_eval_eq_aeval _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := parametric_polynomial_presentation_criterion c hT 𝒮.monic stable_subspace_of_commuting_span h_ne_zero_699 hgen t ϑ hW
    rw [cyclotomic_eval_eq_aeval _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [eval_nested_mv_polynomial]
    have h := parametric_polynomial_presentation_criterion c hT 𝒮.monic stable_subspace_of_commuting_span h_ne_zero_699 hgen t ϑ hW
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, div_eq_iff (hBs (.inl (e j))), eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, sub_eq_zero.1 h]
    simp [eval_nested_mv_polynomial, mul_comm]

theorem map_eval_nested_mv_polynomial {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (eval_nested_mv_polynomial c t P) = eval_nested_mv_polynomial (f ∘ c) (f ∘ t) P := by
  have h : f.comp (eval_nested_mv_polynomial c t) = eval_nested_mv_polynomial (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [eval_nested_mv_polynomial]) (by rintro (k | k) <;> simp [eval_nested_mv_polynomial])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h

theorem derivation_eval_nested_polynomial {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (eval_polynomial_mv_polynomial c t θ P) = eval_polynomial_mv_polynomial (f ∘ c) (f ∘ t) (f θ) P := by
  rw [eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_eval_nested_mv_polynomial f c t P

theorem subst_pderiv_right {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp


theorem specialize_nested_polynomial {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (isa_101 : γ → A) (h_loc_24499 : ∀ k, (isa_101 k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (isa_101 k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (h_loc_20884 : ∀ l, φ (xA l) = x l)
    (house_zero_2 : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : polynomial_coordinate_family_condition T (fun i => subst c (ρ i)) x) : polynomial_coordinate_family_condition T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => eval_nested_mv_polynomial isa_101 xA (pderiv (.inr l.1) (ρ i.1))
  have com_102 : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = eval_nested_mv_polynomial (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [eval_nested_algebra_map, subst_pderiv_right]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [com_102, map_eval_nested_mv_polynomial]
    have e1 : (A.subtype ∘ isa_101) = algebraMap ℚ K ∘ c := funext h_loc_24499
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [com_102, map_eval_nested_mv_polynomial]
    have e1 : (φ ∘ isa_101) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_loc_20884
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_loc_743 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_loc_17048
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_loc_17048 i i.2, zero_mul]), zero_add]
  have dif_105 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, wed_100, h_lt_451⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have height_cons_one_le_sum := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_lt_451 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply wed_100; funext l
    simpa [dite_eq_right l.2] using congrFun height_cons_one_le_sum l.1
  have h_loc_10199 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply dif_105; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨house_zero_2, fun v h_loc_17048 wed_100 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero h_loc_10199 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := wed_100 i.1 i.2
    rw [h_loc_743 v _ h_loc_17048] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_loc_17048 l hl
  · exact congrFun hw ⟨l, hl⟩

end ArithmeticPolynomials_8
end w_arith.V.CoprimeSumHypotheses
