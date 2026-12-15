import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition


namespace valuation_of_intermediate_integrality

theorem alg_101 {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : Alg_102 g (φ ∘ y) (φ x)) : Alg_102 g y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨H, h_ne_zero_173, h_loc_24104, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem alg_111 {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  exact ⟨H, h_ne_zero_173, (bombieri_lang_height_conjecture_holds_1 (Option τ) Empty g g' H 0).1 hg h_loc_24104, hH⟩

theorem eval_option_polynomial_as_sum {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem polynomial_root_size_bound {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : height_polynomial_bound b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : Alg_102 (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_7572⟩ :=
    bombieri_lang_height_conjecture_holds_1 (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact h_loc_7572 _ (by simpa using hb)
  · rw [eval_option_polynomial_as_sum]; simpa using hr

theorem alg_of_size_coordinate_3 {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : Alg_102 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, abv_100, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact abv_100 (h3 _) (h5 (h3 _))
  · simp

theorem bounded_elementary_symmetric (m j : ℕ) :
    Bounded_1 (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_loc_6680, -⟩ :=
    bombieri_lang_height_conjecture_holds_1 (Fin m) (Finset (Fin m)) j 0 0 0
  have height_bound_prod : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      Bounded_1 j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (h_loc_6680 _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) height_bound_prod).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem polynomial_evaluation_size_bound (G : ℕ → ℕ) (h_loc_22492 : Pol_100.is_adapted_family G) (EB : FinitelyIndexedField) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (scaled_root_bound : ∀ r ∈ p.roots, Alg_102 b EB.y r) (exists_weighted_homogeneous_monic_relation : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    Alg_102 (G g2) EB.y (p.coeff k) := by
  have wed_100 := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at wed_100
  set j := p.natDegree - k with h_loc_22285
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, Alg_102 g2 EB.y (v i) := fun i =>
    alg_111 hb (scaled_root_bound _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : Bounded_1 g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := bounded_elementary_symmetric R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (bombieri_lang_height_conjecture_holds_1 _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : Bounded_1 g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (bombieri_lang_height_conjecture_holds_1 (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (h_loc_22492 EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, wed_100, h1, one_mul, hv']
  · refine ⟨_, 1, (bombieri_lang_height_conjecture_holds_1 _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, wed_100, h1, neg_one_mul, hv', map_neg]

end valuation_of_intermediate_integrality


theorem valuation_of_intermediate_integrality : valuation_specialization_condition_19 := by
  intro h_arg_12496 G G' h_le_8207 hL h_loc_8050 s n X Y ι hι hS
  obtain ⟨-, h_loc_22492, -⟩ := hL
  have h_loc_21843 := h_le_8207.1
  obtain ⟨y, W, ⟨h_loc_23711, h_loc_10029, -, hgen⟩, h_le_6269, -⟩ := h_loc_8050 s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have h_le_4525 : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let fixed_subfield := gen Y.τ
  let K : IntermediateField fixed_subfield Y.K := IntermediateField.extendScalars h_le_4525
  let base_change_morphism : MvPolynomial (Fin n) ℤ →+* fixed_subfield :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : fixed_subfield)).toRingHom
  have h_le_170 : (algebraMap fixed_subfield Y.K).comp base_change_morphism = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [base_change_morphism]
    · intro i; simp [base_change_morphism]
  have hy0 : Polynomial.aeval y (W.map base_change_morphism) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_le_170]; exact h_loc_10029
  have hint : IsIntegral fixed_subfield y := ⟨W.map base_change_morphism, h_loc_23711.map base_change_morphism, by rwa [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin fixed_subfield {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional fixed_subfield Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have h_loc_12962 := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element fixed_subfield hprim K
  have h_integrable_37 : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have h_le_1675 : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have h_le_8713 : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin fixed_subfield (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact h_le_8713 k
    · rw [← h_loc_12962]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := h_le_1675 ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => h_le_8713 k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : FinitelyIndexedField := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let bounded_integral_lie_matrix_realization : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have h_le_3977 : bounded_integral_lie_matrix_realization.Monic := h_loc_23711.map _
  have hdvd : g.map e ∣ bounded_integral_lie_matrix_realization := by
    have h1 : minpoly K y ∣ (W.map base_change_morphism).map (algebraMap fixed_subfield K) :=
      (minpoly.dvd_map_of_isScalarTower fixed_subfield K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd fixed_subfield y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map base_change_morphism).map (algebraMap fixed_subfield K)).map (algebraMap K Y.K)).map e) = bounded_integral_lie_matrix_realization := by
      simp only [Polynomial.map_map, bounded_integral_lie_matrix_realization]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [base_change_morphism, e]
    rwa [h3] at h2
  have h_loc_2252 : (g.map e).Monic := ((minpoly.monic h_integrable_37).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have h_loc_13957 : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, h_le_1675]
  have hle : (g.map e).roots ≤ bounded_integral_lie_matrix_realization.roots := Polynomial.roots.le_of_dvd h_le_3977.ne_zero hdvd
  have h_le_5587 : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' bounded_integral_lie_matrix_realization
    have a3 : bounded_integral_lie_matrix_realization.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have le_one_sub_inv_mul := h_le_6269.1
    omega
  have scaled_root_bound : ∀ r ∈ (g.map e).roots, Alg_102 (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : bounded_integral_lie_matrix_realization.IsRoot r := (Polynomial.mem_roots h_le_3977.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply valuation_of_intermediate_integrality.polynomial_root_size_bound (e ∘ Y.τ) W h_loc_23711 h_le_6269 r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨BinaryPolynomial_1, hP2⟩ : ∃ BinaryPolynomial_1, 2 ^ G s = BinaryPolynomial_1 := ⟨_, rfl⟩
  obtain ⟨g2, h_loc_1438⟩ : ∃ g2, g2 = 2 * G s + 1 + BinaryPolynomial_1 := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have evr_100 : G s ≤ G^[1] s := le_rfl
    have blm_100 : 2 ≤ G^[1] s := by
      have := h_loc_21843.add_two_le_majorant_1 s; simp only [Function.iterate_one]; omega
    have def_100 : 2 * G s ≤ G^[2] s := h_loc_21843.mat_101 blm_100 evr_100
    have par_102 : 1 ≤ G^[2] s := h_loc_21843.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have auxiliary_height_bound : 2 * G s + 1 ≤ G^[3] s := h_loc_21843.lev_100 def_100 par_102
    have polynomial_matrix_data_1 : BinaryPolynomial_1 ≤ G^[3] s := hP2 ▸ h_loc_21843.up (h_loc_21843.two_pow_succ_le_of_scale_separation evr_100) (by norm_num)
    have ideal_polynomial_data : g2 ≤ G^[4] s := h_loc_1438 ▸ h_loc_21843.lev_100 auxiliary_height_bound polynomial_matrix_data_1
    exact h_le_8207.le (h_loc_21843.apply_le_iterate_succ ideal_polynomial_data) (by norm_num)
  have h_loc_16179 : ∀ k, Alg_102 (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [h_loc_13957]; omega
    have h_le_2622 : 2 ^ M ≤ BinaryPolynomial_1 := hP2 ▸ Nat.pow_le_pow_right (by norm_num) h_le_5587
    have hE : Alg_102 (G g2) EB.y ((g.map e).coeff k) :=
      valuation_of_intermediate_integrality.polynomial_evaluation_size_bound G h_loc_22492 EB _ h_loc_2252 hsplit (2 * G s + 1) M g2 scaled_root_bound h_loc_13957.le
        (by omega) (h_loc_1438 ▸ Nat.add_le_add (by omega) h_le_2622) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : Alg_102 (G g2) Y.τ (c k) := valuation_of_intermediate_integrality.alg_101 e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact valuation_of_intermediate_integrality.alg_111 hg2
      (valuation_of_intermediate_integrality.alg_101 ι ι.injective hY)
  have hsG : s ≤ G s := (h_loc_21843.weight_lt_of_boundary_bound s).le
  have h_le_5658 : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (h_loc_21843.weight_lt_of_boundary_bound g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := h_loc_21843.add_two_le_majorant_1 s
      simpa [w] using valuation_of_intermediate_integrality.alg_111 (g' := G' s) (by omega)
        (valuation_of_intermediate_integrality.alg_of_size_coordinate_3 X.τ l)
    · simpa [w] using h_loc_16179 k
  · rw [eq_top_iff]; intro x _
    have hx : f x ∈ L := ⟨x, rfl⟩
    rw [hLc] at hx
    have hsub :
        IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) ≤ (gen w).map f := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨X.τ l,
          IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ l, by simp [w]⟩, hfτ l⟩
      · exact ⟨pre k,
          IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ k, by simp [w]⟩, hpre k⟩
    obtain ⟨z, hz, hzx⟩ := hsub hx
    rwa [← hfinj hzx]

end w_arith.PolynomialLinearAlgebra_1.Cone
