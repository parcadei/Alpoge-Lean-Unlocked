import P.EffectiveFormBoundMono_M17151

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)
open polynomial_image_bound (eval_nested_clear_denominators aeval_pderiv_subst quot_of_size_mono bounded_zero_1
  bounded_pderiv_3 bounded_rename_of_le)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace polynomial_height_reduction_2

theorem bounded_of_variable_or_constant (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem degree_coeff_bound_variable (hB : bombieri_lang_height_conjecture_1) {τ : Type} (i : τ) : Bounded_1 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem bounded_det_2 (hB : bombieri_lang_height_conjecture_1) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, Bounded_1 g (M i j)) :
        Bounded_1 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem pointed_extension_degree_bounds (N g W D l' : ℕ) :
    polynomial_degree_bound N g + g + 1 ≤ pointed_extension_degree_bound N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        pointed_extension_degree_bound N g W D l' := by
  have h1 : polynomial_degree_bound N g + g + 1 ≤ pointed_extension_degree_bound N g W D l' := by
    unfold pointed_extension_degree_bound
    have := Nat.le_mul_of_pos_left (polynomial_degree_bound N g + g + 2)
      (by positivity : 0 < 100 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ polynomial_degree_bound N g := by
    unfold polynomial_degree_bound
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem valuation_bound_of_nonzero_eval (hB : bombieri_lang_height_conjecture_1) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : Bounded_1 g P) : Quo_100 g w (aeval w P) :=
  ⟨P, 1, hP, bounded_of_variable_or_constant hB g, by simp, by simp⟩

theorem quot_size_of_change (hB : bombieri_lang_height_conjecture_1) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : Quo_100 g (w ∘ f) y) : Quo_100 g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, bounded_rename_of_le hB ha f,
      bounded_rename_of_le hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem quot_of_size_div_of_common_denom (hB : bombieri_lang_height_conjecture_1) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : Quo_100 g w y) (i : τ)
    (hi : w i ≠ 0) : Quo_100 (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : PointedFieldExtension σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)

theorem quotient_size_sum (hB : bombieri_lang_height_conjecture_1) (hT : multivariate_elimination_condition_3) (hS : 𝓛.Pol_100 g)
    (h_loc_14065 : EtaleSolution 𝓛 c₀ x V A)
    (hν : ∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) (k : polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') :
    Quo_100 (polynomial_degree_bound (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (slice_intersection_dimension_bound (indexed_data_of_matrices ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quot_of_size_mono hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        bounded_of_variable_or_constant hB 1, by simp, by simp [slice_intersection_dimension_bound, indexed_data_of_matrices]⟩
  · have h := (hT σ r g 𝓛 x V A hS h_loc_14065 l).1 (ε a)
    rw [hc] at h
    exact quot_of_size_mono hB (by omega) (quot_of_size_div_of_common_denom hB (quot_size_of_change hB _ _ h) (Sum.inr l)
        (h_loc_14065.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS h_loc_14065 l).2 a
    rw [hc] at h
    exact quot_of_size_mono hB (by omega) (quot_of_size_div_of_common_denom hB (quot_size_of_change hB _ _ h) (Sum.inr l)
        (h_loc_14065.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quot_of_size_mono hB (by omega) (quot_of_size_div_of_common_denom hB (quot_size_of_change hB _ _ h) (Sum.inr l)
        (h_loc_14065.ne_zero l))

omit [DecidableEq σ] in
theorem card_polynomial_family_le_2 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [polynomial_family_space, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_polynomial_variable_le (hr' : r' ≤ card σ) :
    card (PolynomialVariable (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [PolynomialVariable, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem conditional_polynomial_height_bound (hB : bombieri_lang_height_conjecture_1) (hT : multivariate_elimination_condition_3) (hQ : mv_polynomial_coefficient_condition_1)
    (hS : 𝓛.Pol_100 g)
    (h_loc_14065 : EtaleSolution 𝓛 c₀ x V A) (hν : ∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : Bounded_1 b P)
    (hQb : Bounded_1 b Q)
    (hb : b ≤ local_reconstruction_weight (card σ + r) W D l' + polynomial_degree_bound (card σ + r) g)
    (h_loc_22316 : y = aeval (slice_intersection_dimension_bound (indexed_data_of_matrices ε x V A ν)) P / aeval (slice_intersection_dimension_bound (indexed_data_of_matrices ε x V A ν)) Q)
    (hy : y ≠ 0) :
    Quo_100 (pointed_extension_degree_bound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst h_loc_22316
  have h := hQ hB b (polynomial_degree_bound (card σ + r) g + g + 1) _ (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (slice_intersection_dimension_bound (indexed_data_of_matrices ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quotient_size_sum 𝓛 ε c' x V A ν hB hT hS h_loc_14065 hν) (bounded_rename_of_le hB hP _)
        (bounded_rename_of_le hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quot_of_size_mono hB ?_ h
  have hcard := card_polynomial_family_le_2 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold pointed_extension_degree_bound
  generalize card σ + r = N at *
  generalize local_reconstruction_weight N W D l' = C at *
  generalize polynomial_degree_bound N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem pointed_extension_of_bombieri_lang (hB : bombieri_lang_height_conjecture_1) (hT : multivariate_elimination_condition_3) (hQ : mv_polynomial_coefficient_condition_1)
    (hN : coordinate_data_map_compatibility)
    (hC : polynomial_elimination_condition_50) (hS : 𝓛.Pol_100 g) (h_loc_14065 : EtaleSolution 𝓛 c₀ x V A)
    (hν : ∀ b l, Quo_100 g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : AnalyticLocalSection σ s 𝓛.s r)
    (hκ : κ.Regular_1 (indexed_data_of_matrices ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.exists_valuation_adapted_coordinates (indexed_data_of_matrices ε x V A ν) ∨
        (∃ i, y = κ.subset_coordinate_polynomial (indexed_data_of_matrices ε x V A ν) i) ∨
      y = (κ.local_exponent_sum_sub_correction (indexed_data_of_matrices ε x V A ν) D W l').1 / (κ.local_exponent_sum_sub_correction (indexed_data_of_matrices ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.eval2_pderiv_sum_smul_map (indexed_data_of_matrices ε x V A ν) i).1 / (κ.eval2_pderiv_sum_smul_map (indexed_data_of_matrices ε x V A ν) i).2.1) :
    Quo_100 (pointed_extension_degree_bound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := indexed_data_of_matrices ε x V A ν
  set gen := universal_coordinate_data (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (slice_intersection_dimension_bound z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, IndexedCoordinateData.map, universal_coordinate_data, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (slice_intersection_dimension_bound z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => conditional_polynomial_height_bound 𝓛 ε c' x V A ν hB hT hQ hS h_loc_14065 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 blm_100 (bounded_of_variable_or_constant hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (evr_100 i) (bounded_of_variable_or_constant hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ par_102 auxiliary_height_bound (by rw [h4]; rfl) hy0
  · exact key _ _ (def_100 i).1 (def_100 i).2 (by rw [h3 i]; rfl) hy0

end polynomial_height_reduction_2

open polynomial_height_reduction_2 in
theorem polynomial_height_reduction_1 : polynomial_height_reduction_2 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS h_loc_14065 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨h_arg_5844, h_arg_11424⟩ := pointed_extension_degree_bounds (card σ + r) g W D l'
  set z := indexed_data_of_matrices ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (TupleClosureAxioms : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), Bounded_1 n TupleClosureAxioms →
      n ≤ pointed_extension_degree_bound (card σ + r) g W D l' → y = aeval w TupleClosureAxioms →
          Quo_100 (pointed_extension_degree_bound (card σ + r) g W D l') w y := by
    rintro n y TupleClosureAxioms hP hn rfl
    exact quot_of_size_mono hB hn (valuation_bound_of_nonzero_eval hB w hP)
  classical
  obtain ⟨hfin, h_loc_18314⟩ := hL σ s 𝓛.s r W
  let T : AnalyticLocalSection σ s 𝓛.s r → Finset F := fun κ => insert (κ.exists_valuation_adapted_coordinates z)
    (insert ((κ.local_exponent_sum_sub_correction z D W l').1 / (κ.local_exponent_sum_sub_correction z D W l').2.1)
      (Finset.univ.image (κ.subset_coordinate_polynomial z) ∪ Finset.univ.image fun i =>
          (κ.eval2_pderiv_sum_smul_map z i).1 / (κ.eval2_pderiv_sum_smul_map z i).2.1))
  let U : Finset F := (Finset.univ.image (slice_intersection_dimension_bound z) ∪ {aeval x (complement_jacobian fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else eval_nested_mv_polynomial c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.eval2_pderiv_sum_smul_map z i).1 / (κ.eval2_pderiv_sum_smul_map z i).2.1)
            (Finset.mem_univ i))))
  have hme_102 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (PolynomialVariable (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (PolynomialVariable (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => hme_102 κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ monomial_count_bound_1 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h_loc_18314
    have h1 := card_polynomial_family_le_2 𝓛 hs hs' hr'
    have h2 := card_polynomial_variable_le (r := r) hr'
    have h3 : card σ + r + 3 + card (PolynomialVariable (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold auxiliary_monomial_count_bound
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize monomial_count_bound_1 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have abv_100 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quot_of_size_mono hB h_arg_5844 (quotient_size_sum 𝓛 ε c' x V A ν hB hT hS h_loc_14065 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (bounded_det_2 hB _ fun i j => bounded_rename_of_le hB (bounded_pderiv_3 hB (hS.2.2 i) _) _)
        (by simpa using h_arg_11424 r (by omega)) ?_
      rw [complement_jacobian, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aeval_pderiv_subst, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (bounded_det_2 hB _ fun i j => ?_) (h_arg_11424 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact bounded_of_variable_or_constant hB _
        · exact bounded_zero_1 hB _
        · exact bounded_rename_of_le hB (bounded_pderiv_3 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, eval_nested_clear_denominators, ← hcR]
    · refine conditional_polynomial_height_bound 𝓛 ε c' x V A ν hB hT hQ hS h_loc_14065 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (polynomial_family_space (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (bounded_det_2 hB (g := 1) _ fun i j => ?_) (bounded_of_variable_or_constant hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact degree_coeff_bound_variable hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold polynomial_degree_bound
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [slice_intersection_dimension_bound]
    · exact pointed_extension_of_bombieri_lang 𝓛 ε c' x V A ν hB hT hQ hN hC hS h_loc_14065 hν hr' D W l' κ hκ hy0 hy

end w_arith.RelativeForm_1.ProjectiveImageCriterion
