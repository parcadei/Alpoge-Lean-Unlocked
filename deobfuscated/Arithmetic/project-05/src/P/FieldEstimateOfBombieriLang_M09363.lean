module

public import P.ValuationComparisonOfLinearForms_M17209

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 AbcStatement_1 DedekindValuations

private theorem field_estimate_of_bombieri_lang {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (h_loc_24243 : bombieri_lang_conjecture_15) (hS : differential_expansion_in_chart)
    (hR : bombieri_lang_conclusion) (h_mem_2241 : bombieri_lang_hypothesis_1) {G : ℕ → ℕ} (hG : Num_100 G)
    (h_loc_18029 : Pol_100.EquivariantRadialContraction G) (h_loc_5310 : bombieri_lang_bound_2 G) (h_loc_21044 : NumberFieldProjectiveHeights.bombieri_lang_height_condition_5 G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, Alg_102 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, Quo_100 g w (f i)) (h_loc_15676 : BigDivisorial_1 k m (fun l => w (T l)) f)
    (h_loc_22958 : HasTrdeg_1 k K n) (denominator_mul_height_le_prod : IsTranscendenceBasis ℚ fun l => w (T l))
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (exists_homogeneous_specialization : m ≤ g)
    (h_le_6398 : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises_1 w w') :
    Exceptional_1 (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (exists_embedding_tensor_retraction w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with h_arg_6956
  have h_loc_6798 : jacobian_det aev_100 t ≠ 0 := jacobian_det_ne_zero_of_transcendence_basis aev_100 t denominator_mul_height_le_prod
  set P := pair_of_derivation_basis w hgen aev_100 with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * jacobian_det aev_100 t ^ m with hf'
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (add_two_le_window hG b')
  have h_le_422 : g + 2 ≤ G g := add_two_le_window hG g
  have h_le_6187 : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have det_eq_weight_two_minor : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := add_le_prime_window hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := mul_le_prime_power_window hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact add_le_prime_window hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have h_loc_17860 : Y ∘ e0.symm = t := by funext l; simp [hY]
  have h_loc_1263 : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have h_le_5722 : ∀ o, Alg_102 s Y (w o) := fun o =>
    alg_111 (alg_of_size_comp_equiv e0 (hw o)) hgs
  have h_loc_11222 : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, blo_104, A, hcomp, hA⟩ := h_loc_5310 s K (ι) 0 n Y w hcard
    h_loc_1263 h_le_5722 h_loc_11222
  obtain ⟨h_mem_1466, h_loc_22492, -, -, har_101, -⟩ := h_loc_18029
  let E : FinitelyIndexedField := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_loc_2198
  set mul_vec_eq_zero_of_det_ne_zero := G s2 with h_le_7763
  set determinant_product_equations_of_pos := G mul_vec_eq_zero_of_det_ne_zero with h_le_1065
  have h_le_252 : s ≤ s1 := h2 s
  have h_le_2720 : s + 2 ≤ s1 := add_two_le_window hG s
  have h_le_5344 : s1 + 2 ≤ s2 := add_two_le_window hG s1
  have h_le_2854 : s2 + 2 ≤ mul_vec_eq_zero_of_det_ne_zero := add_two_le_window hG s2
  have h_le_5026 : mul_vec_eq_zero_of_det_ne_zero + 2 ≤ determinant_product_equations_of_pos := add_two_le_window hG mul_vec_eq_zero_of_det_ne_zero
  have h_loc_11355 : s1 ≤ s2 := h2 s1
  have h_le_2175 : s2 ≤ mul_vec_eq_zero_of_det_ne_zero := h2 s2
  have h_le_5834 : mul_vec_eq_zero_of_det_ne_zero ≤ determinant_product_equations_of_pos := h2 mul_vec_eq_zero_of_det_ne_zero
  have h_le_696 : G g ≤ s1 := hG.1 hgs
  have h_loc_20260 := h_mem_1466 E g (w i0) (w i0) (hw i0) (hw i0)
  have bounded_field_representation_one : Alg_102 s1 t (1 : K) := by
    have h := h_loc_20260.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact alg_111 (by simpa using h) h_le_696
  have core_of_structural_hypotheses : ∀ l, Alg_102 s1 t (t l) := fun l => alg_111 (h_loc_20260.2.2.2.2.1 l) h_le_696
  have h_loc_84 : ∀ j i, Alg_102 s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := alg_of_size_comp_equiv e0.symm ((hA j).2.1 (.inl i))
    rwa [h_loc_17860] at h
  have hfr : ∀ p, Alg_102 mul_vec_eq_zero_of_det_ne_zero t (valuation_comparison_of_linear_forms A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact alg_111 (h_loc_84 j i) (by omega)
      · exact alg_111 (h_mem_1466 E s1 1 _ bounded_field_representation_one (h_loc_84 j i)).1 h_le_2175
    · fin_cases c
      · exact alg_111 (core_of_structural_hypotheses l) (by omega)
      · exact alg_111 (h_mem_1466 E s1 1 _ bounded_field_representation_one (core_of_structural_hypotheses l)).1 h_le_2175
      · have hinv := (h_mem_1466 E s1 (t l) (t l) (core_of_structural_hypotheses l) (core_of_structural_hypotheses l)).2.2.2.1
        exact (h_mem_1466 E s2 1 _ (alg_111 bounded_field_representation_one h_loc_11355) hinv).1
  have h_loc_14038 : P.M ≤ Fintype.card ι := by
    exact derivation_basis_size_le_card w hgen aev_100
  have hPx : ∀ l, Alg_102 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact bounded_field_representation_one
    · exact alg_111 (hw _) (by omega)
  have map_product_le_add_degree_1 : E.Inv_100 mul_vec_eq_zero_of_det_ne_zero P.x := by
    refine ⟨?_, ?_, fun l => alg_111 (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ mul_vec_eq_zero_of_det_ne_zero
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have h_loc_3566 : ∀ z : K, z ∈ gen (exists_embedding_tensor_retraction w w) := fun z => by
    rw [gen_diagonal_pair, hgen]; trivial
  have h_loc_19776 : ∀ p, Quo_100 determinant_product_equations_of_pos (exists_embedding_tensor_retraction w w) (valuation_comparison_of_linear_forms A t p) := fun p =>
    har_101 E mul_vec_eq_zero_of_det_ne_zero (Fin (P.M + 1)) P.x _ map_product_le_add_degree_1 (hfr p) (h_loc_3566 _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_loc_23203, h_arg_7811⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, exists_embedding_tensor_retraction w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), exists_embedding_tensor_retraction w w' (T' l) = w' (T l) :=
    ⟨fun l => nonzero_coordinate_index w (T l) (htne l), fun l => tensor_retraction_apply w w _ (htne l),
      fun _ _ w' l => tensor_retraction_apply w w' _ (htne l)⟩
  have h_le_7061 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_loc_23203
  have h_ne_zero_352 : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have complex_function_pairing : ∀ i, f' i / P.der_117 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [jacobian_eq_log_deriv_first, show jacobian_det P.aev_100 (P.x ∘ T') = jacobian_det aev_100 t from congrArg (jacobian_det aev_100) h_le_7061]
    change f i * jacobian_det aev_100 t ^ m / (jacobian_det aev_100 t / ∏ l, exists_embedding_tensor_retraction w w (T' l)) ^ m = _
    simp only [h_loc_23203]
    exact mul_pow_div_div_pow h_loc_6798
  have h_loc_18048 : ∀ i, Quo_100 determinant_product_equations_of_pos P.x (f' i / P.der_117 (P.x ∘ T') ^ m) := by
    intro i
    rw [complex_function_pairing i]
    obtain ⟨a, b', ha, hb', analytic_polynomial_condition_of_special_linear, hab⟩ := hf i
    have hq : Quo_100 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', effective_form_bound_mono (bounded_mul_variable_product ha _ m) hmn,
        effective_form_bound_mono hb' (by omega), analytic_polynomial_condition_of_special_linear, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, Alg_102 s t (w l) := fun l => alg_111 (hw l) hgs
    have h1 := (h_loc_22492 E s (ι)).1 w _ hwt hq
    exact har_101 E mul_vec_eq_zero_of_det_ne_zero (Fin (P.M + 1)) P.x _ map_product_le_add_degree_1 (alg_111 h1 (by omega)) (h_loc_3566 _)
  have h_le_6850 : NumberFieldProjectiveHeights.height_pair_condition_1 determinant_product_equations_of_pos P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => bounded_of_variable_or_constant _⟩, ?_, h_loc_18048⟩
    · change P.M + 1 ≤ determinant_product_equations_of_pos; omega
    · rw [h_le_7061]; exact ht
    · intro l; rw [h_le_7061]; exact alg_111 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ determinant_product_equations_of_pos
      have h_le_2611 : m + (n + 1) ≤ G (G g) := add_le_prime_window hG (by omega) (by omega)
      omega
  have h_le_8721 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ determinant_product_equations_of_pos :=
    (card_tensor_indices_le hG blo_104 (by
      have h_le_2405 : G g + 2 ≤ G (G g) := add_two_le_window hG _
      have := add_le_prime_window hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans h_le_5834
  have hfb := tensor_bound_of_generators h_loc_24243 hS hR h_mem_2241 w hgen h_loc_22958 aev_100 t denominator_mul_height_le_prod f h_loc_15676 (Y ∘ Sum.inl) A hcomp
  have h_loc_24506 : NumberFieldProjectiveHeights.MatrixNormConvexity determinant_product_equations_of_pos P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), h_le_8721,
      (chart_parameter_vector A t : _ → K), fun l => h_loc_19776 _,
      hfb⟩
  have h_loc_12721 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraic_independent_divisorial_tail h_loc_15676 (pow_ne_zero m h_loc_6798)
  rcases h_loc_21044 determinant_product_equations_of_pos P T' m f' h_le_6850 h_loc_24506 h_loc_12721 F (exists_embedding_tensor_retraction w w') (specialises_diagonal_pair hspec) with
    hE | hH
  · left
    exact exceptional_congr (fun l => h_arg_7811 F w' l) hE
  · right
    have h0 : P.projective_height_1 (exists_embedding_tensor_retraction w w') = 0 := derivation_basis_height_bound w hgen aev_100 _
    have h1 : (G determinant_product_equations_of_pos : ℝ) * P.projective_height_1 (exists_embedding_tensor_retraction w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem number_field_valuation_condition_162 : bombieri_lang_reduction_condition := by
  intro h_loc_8922 h_loc_4808 h_loc_24243 hS hR h_mem_2241 G G' hL h_loc_18029 h_loc_5310 h_loc_21044 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_loc_15676 F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := gen_minor_coordinates_eq_top V θ hb hθ
  have h_loc_22958 : HasTrdeg_1 k V.coordinate_field_of_two_families n := has_trdeg_of_algebraic_generators t w ht hw hgen
  have denominator_mul_height_le_prod : IsTranscendenceBasis ℚ t := transcendence_basis_of_bounded_algebraicity t w ht hw hgen
  obtain ⟨aev_100⟩ := h_loc_4808 _ n (h_loc_8922 k _ n h_loc_22958)
  have h_inj_117 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have h_le_6398 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_inj_117
  obtain ⟨combine_invariant_families, h_loc_15996⟩ : ∃ combine_invariant_families : Option (Fin (V.M + 1)) → F,
      combine_invariant_families = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises_1 w combine_invariant_families := h_loc_15996 ▸ specialises_minor_coordinates V θ hb x hx hxb
  rcases field_estimate_of_bombieri_lang h_loc_24243 hS hR h_mem_2241 hG h_loc_18029 h_loc_5310 h_loc_21044 w hgen (fun l => some (T l)) ht hw none f
    hf h_loc_15676 h_loc_22958 denominator_mul_height_le_prod aev_100 (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F combine_invariant_families hspec with hE | hH
  · left
    have hyT : (fun l => combine_invariant_families (some (T l))) = fun l => x (T l) / x b := by subst h_loc_15996; rfl
    rw [hyT] at hE
    refine exceptional_mono_1 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact maj_100 hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
    have h_loc_9470 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have h_lt_325 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (exists_embedding_tensor_retraction w combine_invariant_families) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine log_height_le_pair_height w combine_invariant_families _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, minor_coordinate_eq_zero_iff]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [h_loc_15996, div_eq_inv_mul]
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := maj_100 hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have h_le_5509 : d ≤ G^[7] (g + d) :=
        maj_100 hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := add_le_prime_window hG ha h_le_5509
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact maj_100 hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (exists_embedding_tensor_retraction w combine_invariant_families) / d :=
          div_le_div_of_nonneg_right hxy h_loc_9470.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_lt_325

end w_arith.V.SchemeSetting_1
