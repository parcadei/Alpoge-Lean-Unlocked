module
public import P.ProjectiveImageCriterion_M11438

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module

namespace Fra_100

variable {K F : Type} [Field K] [Field F]

def has_value_at (z : FieldValuedPoint K F) (y : K) (y' : F) : Prop := ∃ h : y ∈ z.A, z.φ ⟨y, h⟩ = y'

variable {z : FieldValuedPoint K F}

theorem has_value_at.weight_parity_of_finite_steps (a : z.A) : has_value_at z a (z.φ a) := ⟨a.2, rfl⟩

theorem has_value_at.transfer_of_surjective_reindexing {y : K} {y' : F} (h : has_value_at z y y') : z.val y = y' := by
  obtain ⟨hy, rfl⟩ := h
  unfold FieldValuedPoint.val
  simp [hy]

theorem has_value_at.has_value_at_congr {y : K} {y' y'' : F} (h : has_value_at z y y') (e : y' = y'') : has_value_at z y y'' :=
  e ▸ h

theorem has_value_at.integral_frame_root_estimate {y' : F} (h : has_value_at z 0 y') : y' = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have e : (⟨0, h0⟩ : z.A) = 0 := rfl
  rw [e, map_zero]

theorem has_value_at.add {a b : K} {a' b' : F} (ha : has_value_at z a a') (hb : has_value_at z b b') :
    has_value_at z (a + b) (a' + b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.add_mem ha hb, map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem has_value_at.fg_adjoin_and_is_transcendence_basis {a b : K} {a' b' : F} (ha : has_value_at z a a') (hb : has_value_at z b b') :
    has_value_at z (a - b) (a' - b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.sub_mem ha hb, map_sub z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem has_value_at.mul {a b : K} {a' b' : F} (ha : has_value_at z a a') (hb : has_value_at z b b') :
    has_value_at z (a * b) (a' * b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.mul_mem ha hb, map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem has_value_at.power_series_condition_map (n : ℤ) : has_value_at z (n : K) (n : F) := by
  simpa using has_value_at.weight_parity_of_finite_steps (z := z) (n : z.A)

theorem has_value_at.natCast (n : ℕ) : has_value_at z (n : K) (n : F) := by
  simpa using has_value_at.weight_parity_of_finite_steps (z := z) (n : z.A)

theorem has_value_at.exi_104 {a : K} {a' : F} (ha : has_value_at z a a') (hi : a⁻¹ ∈ z.A) : has_value_at z a⁻¹ a'⁻¹ := by
  refine ⟨hi, ?_⟩
  obtain ⟨ha, rfl⟩ := ha
  by_cases h0 : a = 0
  · have e1 : (⟨a, ha⟩ : z.A) = 0 := Subtype.ext h0
    have e2 : (⟨a⁻¹, hi⟩ : z.A) = 0 := Subtype.ext (by simp [h0])
    rw [e1, e2, map_zero, inv_zero]
  · have e : (⟨a⁻¹, hi⟩ : z.A) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])

theorem has_value_at.pol_100 {ι : Type} (s : Finset ι) {a : ι → K} {a' : ι → F} (h : ∀ i, has_value_at z (a i) (a' i)) :
    has_value_at z (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using has_value_at.weight_parity_of_finite_steps (z := z) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem has_value_at.det {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {M' : Matrix n n F}
    (h : ∀ i j, has_value_at z (M i j) (M' i j)) : has_value_at z M.det M'.det := by
  choose hm wed_100 using h
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have e1 : ((N.det : z.A) : K) = M.det := by
    rw [show ((N.det : z.A) : K) = z.A.subtype N.det from rfl, RingHom.map_det]
    congr 1
  have e2 : z.φ N.det = M'.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact wed_100 i j
  have h := has_value_at.weight_parity_of_finite_steps (z := z) N.det
  rwa [e2, e1] at h

theorem has_value_at.aeval {ι : Type} {X : ι → K} {x : ι → F} (hX : ∀ l, has_value_at z (X l) (x l))
    (p : MvPolynomial ι ℤ) : has_value_at z (aeval X p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using has_value_at.power_series_condition_map (z := z) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (hX l)

theorem derivation_mv_polynomial_aeval [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (Y : ι → K)
    (p : MvPolynomial ι ℤ) : D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) = aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) = Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

theorem derivation_inverse_quotient_value [CharZero K] (D : Derivation ℚ K K) (c : ℕ) {p q : K} {p' q' dp dq : F} (hp : has_value_at z p p')
    (hq : has_value_at z q q') (h_mem_1918 : q⁻¹ ∈ z.A) (factorial_smul_divided_power : has_value_at z (D p) dp) (hdi_100 : has_value_at z (D q) dq)
    (hu : (p / q + c)⁻¹ ∈ z.A) :
    has_value_at z (D (p / q + c) / (p / q + c)) ((dp * q' - p' * dq) / q' ^ 2 / (p' / q' + c)) := by
  have hu' : has_value_at z (p / q + c) (p' / q' + c) := by
    simp only [div_eq_mul_inv]
    exact (hp.mul (hq.exi_104 h_mem_1918)).add (has_value_at.natCast c)
  have e : D (p / q + c) / (p / q + c) = q⁻¹ * q⁻¹ * (q * D p - p * D q) * (p / q + c)⁻¹ := by
    rw [map_add, D.leibniz_div, D.map_natCast, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact ((((hq.exi_104 h_mem_1918).mul (hq.exi_104 h_mem_1918)).mul ((hq.mul factorial_smul_divided_power).fg_adjoin_and_is_transcendence_basis (hp.mul hdi_100))).mul (hu'.exi_104 hu)).has_value_at_congr
    (by ring)

theorem tangent_vector_unique (S : System) {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.CubicSplittingHeightData x v) (s : S.σ)
    (w : S.σ ⊕ S.ν → F) (h1 : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (h2 : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0) : w = v s := by
  obtain ⟨-, dif_105, hv1, polynomial_span_condition_holds⟩ := hx
  set δ : S.ν → F := fun j => w (.inr j) - v s (.inr j) with hδ
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec δ = 0 := by
    funext i
    have e1 := h2 i
    have e2 := polynomial_span_condition_holds s i
    rw [Fintype.sum_sum_type] at e1 e2
    simp only [h1] at e1
    simp only [hv1] at e2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hδ]
    rw [Finset.sum_congr rfl fun j _ => (by ring : aeval x (pderiv (.inr j) (S.ρ i)) * (w (.inr j) - v s (.inr j)) =
      w (.inr j) * aeval x (pderiv (.inr j) (S.ρ i)) - v s (.inr j) * aeval x (pderiv (.inr j) (S.ρ i))),
      Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero dif_105 hmul
  funext l
  cases l with
  | inl t => rw [h1, hv1]
  | inr j => exact sub_eq_zero.1 (congrFun h0 j)

def exists_embedding_tensor_retraction {S : System} {lead : S.B → S.σ} (M : S.ProjectiveImageCriterion lead) (k : S.Frame) (i : Fin M.P.n) : M.P.K :=
  S.triple_frame_value lead M.X k (M.free i)

end Fra_100

open Fra_100

theorem arithmetic_polynomial_estimate_8 : projective_image_estimate_of_admissible_error := by
  intro h_le_6571 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_le_6571 M.P
    {k : S.Frame // (∀ i, exists_embedding_tensor_retraction M k i ≠ 0) ∧ M.P.der_117 (exists_embedding_tensor_retraction M k) ≠ 0} (fun k => exists_embedding_tensor_retraction M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aev_100 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (exists_embedding_tensor_retraction M p.1 p.2)⁻¹), fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d (Set.mem_univ d)
  refine ⟨C, ?_⟩
  intro F _ _ hd x v z hx _ hG hq hX a b ha hb
  have h_loc_5661 : ∀ l, has_value_at z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_mem_1793 : ∀ j l, M.P.aev_100 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aev_100 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (exists_embedding_tensor_retraction M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (exists_embedding_tensor_retraction M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have has_deriv_at_radial_eval : ∀ j l, has_value_at z (M.P.aev_100 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_mem_1793 j l⟩) = v (M.free j).1 := by
      refine tangent_vector_unique S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_mem_1793 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_mem_1793 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have wed_100 := has_value_at.pol_100 Finset.univ fun l =>
          (has_value_at.aeval h_loc_5661 (pderiv l (S.ρ i))).mul (has_value_at.weight_parity_of_finite_steps (z := z) ⟨_, h_mem_1793 j l⟩)
        rw [← derivation_mv_polynomial_aeval, M.zero i, map_zero] at wed_100
        rw [← wed_100.integral_frame_root_estimate]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_mem_1793 j l, congrFun hw l⟩
  have hU : ∀ k i, has_value_at z (exists_embedding_tensor_retraction M k i) (S.triple_frame_value lead x k (M.free i)) := by
    intro k i
    simp only [exists_embedding_tensor_retraction, System.triple_frame_value, div_eq_mul_inv]
    exact ((h_loc_5661 _).mul ((h_loc_5661 _).exi_104 (hinv _))).add (has_value_at.natCast _)
  have blo_104 : ∀ k, has_value_at z (M.P.der_117 (exists_embedding_tensor_retraction M k)) (S.evaluate_indexed_coordinates lead x v k) := by
    intro k
    have h := has_value_at.det (z := z) (M := Matrix.of fun i j => M.P.aev_100 j (exists_embedding_tensor_retraction M k i) / exists_embedding_tensor_retraction M k i)
      fun i j => derivation_inverse_quotient_value (M.P.aev_100 j) (k.2.2 (M.free i) : ℕ) (h_loc_5661 _) (h_loc_5661 _) (hinv _) (has_deriv_at_radial_eval j _)
        (has_deriv_at_radial_eval j _) (hUinv k i)
    refine h.has_value_at_congr ?_
    rw [System.evaluate_indexed_coordinates, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_ne_zero_1097 : ∀ k, (S.evaluate_indexed_coordinates lead x v k ≠ 0 ∧ ∀ t, S.triple_frame_value lead x k t ≠ 0) →
      (∀ i, exists_embedding_tensor_retraction M k i ≠ 0) ∧ M.P.der_117 (exists_embedding_tensor_retraction M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.integral_frame_root_estimate
    · have h := blo_104 k
      rw [h0] at h
      exact h.integral_frame_root_estimate
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_ne_zero_1097 _ (ha w)⟩) (fun w => ⟨b w, h_ne_zero_1097 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold adelic_height
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(blo_104 (a w)).transfer_of_surjective_reindexing]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (exists_embedding_tensor_retraction M (b w) i)) ≠ 1 := by
      have wed_100 : ∀ i, z.val (exists_embedding_tensor_retraction M (b w) i) = S.triple_frame_value lead x (b w) (M.free i) := fun i => (hU (b w) i).transfer_of_surjective_reindexing
      simp only [wed_100]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(blo_104 (b w)).transfer_of_surjective_reindexing]
    by_cases h : ∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end w_arith.V.ValuationIntegralityCriterion
