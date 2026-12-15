import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

section h_arg_8649

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aeval_homogeneous_smul {σ R S : Type} [Fintype σ] [CommRing R] [CommRing S]
    [Algebra R S]
    {φ : MvPolynomial σ R} {n : ℕ} (h : φ.IsHomogeneous n) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : Finsupp.weight 1 d = n := h (mem_support_iff.1 hd)
  have hsum : ∑ i, d i = n := by
    rw [← hd', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

def transform_homogeneous_polynomial {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L) :
    MvPolynomial (Fin (M + 1)) L :=
  ∑ k ∈ Finset.range (N + 1), X 0 ^ (N - k) * homogeneousComponent k P

theorem homogenize_is_homogeneous_2 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L) :
    (transform_homogeneous_polynomial N P).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : N - k + k = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have h := (isHomogeneous_X_pow (0 : Fin (M + 1)) (N - k) (R := L)).mul
    (homogeneousComponent_isHomogeneous k P)
  rwa [hk'] at h

theorem aeval_homogenize_of_eq_one_1 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L)
    (hN : P.totalDegree ≤ N) (v : Fin (M + 1) → K) (wed_100 : v 0 = 1) :
    aeval v (transform_homogeneous_polynomial N P) = aeval v P := by
  have hP : ∑ k ∈ Finset.range (N + 1), homogeneousComponent k P = P := by
    conv_rhs => rw [← sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => homogeneousComponent_eq_zero k P ?_
    · simp only [Finset.mem_range] at hk ⊢; omega
    · simp only [Finset.mem_range] at hk; omega
  conv_rhs => rw [← hP]
  simp only [transform_homogeneous_polynomial, map_sum, map_mul, map_pow, aeval_X, wed_100, one_pow, one_mul]

theorem exists_homogeneous_coordinates_1 (X X' : ProjectiveImageCriterion L K) : ∃ (N : ℕ)
    (q : Fin (X'.M + 1) → MvPolynomial (Fin (X.M + 1)) L), (∀ i, (q i).IsHomogeneous N) ∧
      aeval X.x (q 0) ≠ 0 ∧ ∀ i, aeval X.x (q i) = aeval X.x (q 0) * X'.x i := by
  classical
  have hx : (fun j => X.x j / X.x 0) = X.x := funext fun j => by rw [X.x_zero, div_one]
  have exists_mvpolynomial_of_bivariate : ∀ a ∈ X.exists_chart_for_parameter_fiber 0, ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval X.x P = a := by
    intro a ha
    rw [ProjectiveImageCriterion.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval, hx] at ha
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, hP⟩
  choose a s ha hs hs0 height_ratio_le using fun i => exists_factor_of_residue_zero X 0 (X'.x i)
  choose A hA using fun i => exists_mvpolynomial_of_bivariate (a i) (ha i)
  choose S hS using fun i => exists_mvpolynomial_of_bivariate (s i) (hs i)
  let P : Fin (X'.M + 1) → MvPolynomial (Fin (X.M + 1)) L :=
    fun i => A i * ∏ j ∈ Finset.univ.erase i, S j
  have hP : ∀ i, aeval X.x (P i) = X'.x i * ∏ j, s j := by
    intro i
    simp only [P, map_mul, map_prod, hA, hS]
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), height_ratio_le i, ← mul_assoc,
      div_mul_cancel₀ _ (hs0 i)]
  let N := Finset.univ.sup fun i => (P i).totalDegree
  have hq : ∀ i, aeval X.x (transform_homogeneous_polynomial N (P i)) = X'.x i * ∏ j, s j := fun i => by
    rw [aeval_homogenize_of_eq_one_1 N (P i) (Finset.le_sup (f := fun i => (P i).totalDegree)
      (Finset.mem_univ i)) X.x X.x_zero, hP i]
  refine ⟨N, fun i => transform_homogeneous_polynomial N (P i),
    fun i => homogenize_is_homogeneous_2 N (P i), ?_, fun i => ?_⟩
  · rw [hq 0, X'.x_zero, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  · rw [hq i, hq 0, X'.x_zero]
    ring

theorem aeval_mem_subfield [CharZero L] {σ : Type} (F' : IntermediateField ℚ L)
    (P : MvPolynomial σ L)
    (v : σ → L) (hc : ∀ d, P.coeff d ∈ F') (wed_100 : ∀ i, v i ∈ F') : aeval v P ∈ F' := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (wed_100 i) _)

end h_arg_8649

theorem height_transfer_of_proper_reduction : HeightTransfer_1 := by
  intro L K _ _ _ _ X X' F _ _ _ hF hd
  classical
  obtain ⟨N, q, hq, tan_101, h_loc_6467⟩ := exists_homogeneous_coordinates_1 X X'
  obtain ⟨t, ht⟩ := hF
  let ι : F →ₐ[ℚ] L := (algebraMap F L).toRatAlgHom
  let C : Finset L := Finset.univ.biUnion fun i => (q i).support.image (q i).coeff
  let S : Finset L := t.image ι ∪ C
  let F' : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S : Set L)
  have hF' : (⊤ : IntermediateField ℚ F').FG :=
    (IntermediateField.fg_top_iff (E := F')).2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset S))
  have hι : ∀ a : F, algebraMap F L a ∈ F' := by
    intro a
    have ha : a ∈ IntermediateField.adjoin ℚ (t : Set F) := ht ▸ IntermediateField.mem_top
    have h1 : ι a ∈ (IntermediateField.adjoin ℚ (t : Set F)).map ι :=
      (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono _ _ _ ?_ h1
    rintro _ ⟨b, hb, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  have hcoeff : ∀ i d, (q i).coeff d ∈ F' := by
    intro i d
    by_cases h : (q i).coeff d = 0
    · rw [h]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 h)⟩
  refine ⟨F', hF', fun G e hG hne_106 => ?_⟩
  have complex_function_pairing : ((MvPolynomial.bind₁ q G) * q 0).IsHomogeneous (N * e + N) :=
    (hG.aeval q hq).mul (hq 0)
  have key := hd _ _ complex_function_pairing fun y hy => by
    set z : Fin (X'.M + 1) → L := fun i => MvPolynomial.aeval (algebraMap F L ∘ y) (q i)
      with h_arg_1171
    rw [map_mul, MvPolynomial.aeval_bind₁]
    by_cases hz : z = 0
    · have h0 : MvPolynomial.aeval (algebraMap F L ∘ y) (q 0) = 0 := congrFun hz 0
      rw [h0, mul_zero]
    · have h_loc_4881 : ∀ i, z i ∈ F' := fun i =>
        aeval_mem_subfield F' (q i) _ (hcoeff i) fun j => hι (y j)
      let y' : Fin (X'.M + 1) → F' := fun i => ⟨z i, h_loc_4881 i⟩
      have hy' : (algebraMap F' L ∘ y') = z := funext fun i => rfl
      have exists_ad_nilpotent_eigenvector_of_row_pairings : point_character_compatible X' (algebraMap F' L ∘ y') := by
        rw [hy']
        refine ⟨hz, fun R r hR hlo_118 => ?_⟩
        have h1 := hy.2 (MvPolynomial.bind₁ q R) (N * r) (hR.aeval q hq) (by
          rw [MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval X.x (q i)) =
            fun i => MvPolynomial.aeval X.x (q 0) * X'.x i
            from funext h_loc_6467, aeval_homogeneous_smul hR, hlo_118, mul_zero])
        rwa [MvPolynomial.aeval_bind₁] at h1
      have h2 := hne_106 y' exists_ad_nilpotent_eigenvector_of_row_pairings
      rw [hy'] at h2
      rw [h2, zero_mul]
  rw [map_mul, MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval X.x (q i)) =
            fun i => MvPolynomial.aeval X.x (q 0) * X'.x i
    from funext h_loc_6467, aeval_homogeneous_smul hG] at key
  simpa [tan_101] using key

end w_arith.ValuedFieldExtensions_1
