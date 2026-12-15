module
public import P.IntegralDifferentialBasis_M66931
public import P.ValuationComparisonOfLinearForms_M17209

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.V.SchemeSetting_1.DedekindValuations AbcStatement_1

namespace local_valuation_bound_4

theorem jacobian_coordinate_formula {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (h_mem_1880 : jacobian_det aev_100 τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, jacobian_det aev_100 (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ jacobian_det aev_100 u ≠ 0 ∧
      a / (jacobian_det aev_100 u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have h_loc_7 : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (jacobian_det aev_100 (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have h_le_8109 : jacobian_det aev_100 y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact h_mem_1880 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have wed_100 : O.valuation (jacobian_det aev_100 y) ≠ 0 := (Valuation.ne_zero_iff _).2 h_le_8109
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (valuation_eq_one_or_add_one_eq_one O (h_loc_7 p l)).resolve_left h
  have h_loc_3793 : jacobian_det aev_100 u = jacobian_det aev_100 y := by
    refine (congrArg (jacobian_det aev_100) (funext fun l => ?_)).trans
      (jacobian_det_add_indicator aev_100 y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have height_bound_prod : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, h_loc_3793 ▸ h_le_8109, ?_⟩
  rw [h_loc_3793, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem height_bound_prod _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (jacobian_det aev_100 y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (jacobian_det aev_100 (z i e)) ≤ O.valuation (jacobian_det aev_100 y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 wed_100)).2 h1

theorem valuation_basis_of_generators {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (h_loc_24243 : bombieri_lang_conjecture_15) (h_loc_16078 : MonotoneChainCompleteness.ArithmeticValuations.finite_place_condition) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : jacobian_det aev_100 t ≠ 0) (f : Fin (n + 1) → K)
    (hf : BigDivisorial_1 k m t f) (i : Fin (n + 1)) :
    height_pair_condition (pair_of_derivation_basis w hw aev_100) m 0 (f i * jacobian_det aev_100 t ^ m) := by
  intro O b hO _
  have h_loc_852 : IsDivisorial_1 k n (show ValuationSubring K from O) := h_loc_16078 k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O h_loc_852
  obtain ⟨ev, -, exi_115⟩ := h_loc_24243 k K n m aev_100
  have ha : f i * jacobian_det aev_100 t ^ m = ∑ a, c a * ∏ e, jacobian_det aev_100 (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [exi_115 fun _ => t] at h1
    simp only [exi_115] at h1
    simpa [jacobian_det, Finset.prod_const] using h1
  choose d hd using fun l => exists_transform_valuation_eq_one O (t l)
  obtain ⟨u, hu, h_loc_3793, hmem⟩ := jacobian_coordinate_formula aev_100 O (fun l => field_triple_1 (t l) (d l)) hd
    (jacobian_det_transform_ne_zero aev_100 t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [jacobian_eq_log_deriv_first (pair_of_derivation_basis w hw aev_100) u]
    exact div_ne_zero h_loc_3793 (Finset.prod_ne_zero_iff.2 fun l _ => ne_zero_of_valuation_eq_one O (hu l))
  · rw [jacobian_eq_log_deriv_first (pair_of_derivation_basis w hw aev_100) u, pow_zero, one_mul]
    exact hmem

theorem projective_height_error_bound {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_loc_24243 : bombieri_lang_conjecture_15) (h_loc_16078 : MonotoneChainCompleteness.ArithmeticValuations.finite_place_condition) {G : ℕ → ℕ} (hG : Num_100 G)
    (h_loc_18029 : Pol_100.EquivariantRadialContraction G) (h_loc_21044 : polynomial_submodule_integrality_condition.bombieri_lang_height_condition_5 G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, Alg_102 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, Quo_100 g w (f i)) (h_loc_15676 : BigDivisorial_1 k m (fun l => w (T l)) f)
    (denominator_mul_height_le_prod : IsTranscendenceBasis ℚ fun l => w (T l)) (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (exists_homogeneous_specialization : m ≤ g) (h_le_6398 : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : Specialises_1 w w') :
    Exceptional_1 (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (exists_embedding_tensor_retraction w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have h_loc_6798 : jacobian_det aev_100 t ≠ 0 := jacobian_det_ne_zero_of_transcendence_basis aev_100 t denominator_mul_height_le_prod
  set P := pair_of_derivation_basis w hgen aev_100
  set f' : Fin (P.n + 1) → P.K := fun i => f i * jacobian_det aev_100 t ^ m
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
  obtain ⟨h_mem_1466, h_loc_22492, -, -, har_101, -⟩ := h_loc_18029
  let E : FinitelyIndexedField := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_loc_2198
  have h_le_252 : s + 2 ≤ s1 := add_two_le_window hG s
  have h_loc_11355 : s1 + 2 ≤ s2 := add_two_le_window hG s1
  have h_le_696 : G g ≤ s1 := hG.1 hgs
  have h_loc_20260 := h_mem_1466 E g (w i0) (w i0) (hw i0) (hw i0)
  have bounded_field_representation_one : Alg_102 s1 t (1 : K) := by
    have h := h_loc_20260.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact alg_111 (by simpa using h) h_le_696
  have h_loc_14038 : P.M ≤ Fintype.card ι := derivation_basis_size_le_card w hgen aev_100
  have hPx : ∀ l, Alg_102 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact bounded_field_representation_one
    · exact alg_111 (hw _) (by omega)
  have map_product_le_add_degree_1 : E.Inv_100 s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have h_loc_3566 : ∀ z : K, z ∈ gen (exists_embedding_tensor_retraction w w) := fun z => by
    rw [gen_diagonal_pair, hgen]; trivial
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_loc_23203, h_arg_7811⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, exists_embedding_tensor_retraction w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), exists_embedding_tensor_retraction w w' (T' l) = w' (T l) :=
    ⟨fun l => nonzero_coordinate_index w (T l) (htne l), fun l => tensor_retraction_apply w w _ (htne l),
      fun _ _ w' l => tensor_retraction_apply w w' _ (htne l)⟩
  have h_le_7061 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_loc_23203
  have complex_function_pairing : ∀ i, f' i / P.der_117 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [jacobian_eq_log_deriv_first, show jacobian_det P.aev_100 (P.x ∘ T') = jacobian_det aev_100 t from
      congrArg (jacobian_det aev_100) h_le_7061]
    change f i * jacobian_det aev_100 t ^ m / (jacobian_det aev_100 t / ∏ l, exists_embedding_tensor_retraction w w (T' l)) ^ m = _
    simp only [h_loc_23203]
    exact mul_pow_div_div_pow h_loc_6798
  have h_loc_18048 : ∀ i, Quo_100 s2 P.x (f' i / P.der_117 (P.x ∘ T') ^ m) := by
    intro i
    rw [complex_function_pairing i]
    obtain ⟨a, b', ha, hb', analytic_polynomial_condition_of_special_linear, hab⟩ := hf i
    have hq : Quo_100 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', effective_form_bound_mono (bounded_mul_variable_product ha _ m) hmn,
        effective_form_bound_mono hb' (by omega), analytic_polynomial_condition_of_special_linear, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, Alg_102 s t (w l) := fun l => alg_111 (hw l) hgs
    have h1 := (h_loc_22492 E s ι).1 w _ hwt hq
    exact har_101 E s1 (Fin (P.M + 1)) P.x _ map_product_le_add_degree_1 (alg_111 h1 (by omega)) (h_loc_3566 _)
  have h_le_6850 : NumberFieldProjectiveHeights.height_pair_condition_1 s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => bounded_of_variable_or_constant _⟩, ?_, h_loc_18048⟩
    · change P.M + 1 ≤ s2; omega
    · rw [h_le_7061]; exact ht
    · intro l; rw [h_le_7061]; exact alg_111 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have h_le_2611 : m + (n + 1) ≤ G (G g) := add_le_prime_window hG (by omega) (by omega)
      omega
  have height_ratio_le : ∀ i, polynomial_submodule_integrality_condition.height_pair_condition P m 0 (f' i) :=
    valuation_basis_of_generators h_loc_24243 h_loc_16078 w hgen aev_100 t htne h_loc_6798 f h_loc_15676
  have h_loc_12721 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraic_independent_divisorial_tail h_loc_15676 (pow_ne_zero m h_loc_6798)
  rcases h_loc_21044 s2 P T' m f' h_le_6850 height_ratio_le h_loc_12721 F (exists_embedding_tensor_retraction w w') (specialises_diagonal_pair hspec) with hE | hH
  · left
    exact exceptional_congr (fun l => h_arg_7811 F w' l) hE
  · right
    have h0 : P.projective_height_1 (exists_embedding_tensor_retraction w w') = 0 := derivation_basis_height_bound w hgen aev_100 _
    have h1 : (G s2 : ℝ) * P.projective_height_1 (exists_embedding_tensor_retraction w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end local_valuation_bound_4

open local_valuation_bound_4 in
theorem local_valuation_estimate : local_valuation_bound_4 := by
  intro h_loc_8922 h_loc_4808 h_loc_24243 h_loc_16078 G G' hL h_loc_18029 h_loc_21044 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_loc_15676 F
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
  rcases projective_height_error_bound h_loc_24243 h_loc_16078 hG h_loc_18029 h_loc_21044 w hgen (fun l => some (T l)) ht hw none f hf h_loc_15676 denominator_mul_height_le_prod aev_100
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F combine_invariant_families hspec
    with hE | hH
  · left
    have hyT : (fun l => combine_invariant_families (some (T l))) = fun l => x (T l) / x b := by subst h_loc_15996; rfl
    rw [hyT] at hE
    refine exceptional_mono_1 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact maj_100 hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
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
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        maj_100 hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have h_le_8493 : d ≤ G^[5] (g + d) :=
        maj_100 hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := add_le_prime_window hG ha h_le_8493
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact maj_100 hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (exists_embedding_tensor_retraction w combine_invariant_families) / d :=
          div_le_div_of_nonneg_right hxy h_loc_9470.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_lt_325

end w_arith.polynomial_submodule_integrality_condition
