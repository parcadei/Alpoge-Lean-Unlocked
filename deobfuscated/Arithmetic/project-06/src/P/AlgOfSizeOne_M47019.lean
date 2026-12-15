module
public import P.PointTransferHypotheses_M87404
public import P.ProjectiveHeightErrorBound_M78901
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.V.SchemeSetting_1.DedekindValuations AbcStatement_1
open w_arith.polynomial_submodule_integrality_condition w_arith.polynomial_submodule_integrality_condition.local_valuation_bound_4

namespace number_field_valuation_comparison_condition

theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, log_height_add_le_of_finrank_le, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, log_height_add_le_of_finrank_le (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def support_coordinate_polynomial {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (coordinate_index_type w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (nonzero_coordinate_index w i h)

theorem aeval_diagonal_coordinate {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (exists_embedding_tensor_retraction w w) (support_coordinate_polynomial w i) = w i := by
  unfold support_coordinate_polynomial
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, tensor_retraction_apply]

theorem aeval_tensor_retraction {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : Bounded_1 g p) :
    Bounded_1 (2 * g) (aeval (support_coordinate_polynomial w) p) ∧ aeval (exists_embedding_tensor_retraction w w) (aeval (support_coordinate_polynomial w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, exi_115, -⟩ :=
    bombieri_lang_height_conjecture_holds_1 ι (Fin (Nat.card (coordinate_index_type w) + 1)) g 1 p 0
  obtain ⟨-, h_loc_23187, hX', -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin (Nat.card (coordinate_index_type w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := exi_115 hp (support_coordinate_polynomial w) fun i => by
      unfold support_coordinate_polynomial
      split_ifs
      · exact h_loc_23187
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (aeval_diagonal_coordinate w))

theorem projective_height_error_bound {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_loc_24243 : bombieri_lang_conjecture_15) (h_loc_16078 : MonotoneChainCompleteness.ArithmeticValuations.finite_place_condition) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (h_loc_12512 : NumberFieldProjectiveHeights.uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, Alg_102 g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, Quo_100 g w (f i)) (h_loc_15676 : BigDivisorial_1 k m (fun l => w (T l)) f)
    (denominator_mul_height_le_prod : IsTranscendenceBasis ℚ fun l => w (T l)) (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises_1 w w') :
    Exceptional_1 (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (exists_embedding_tensor_retraction w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have h_loc_6798 : jacobian_det aev_100 t ≠ 0 := jacobian_det_ne_zero_of_transcendence_basis aev_100 t denominator_mul_height_le_prod
  set P := pair_of_derivation_basis w hgen aev_100
  set f' : Fin (P.n + 1) → P.K := fun i => f i * jacobian_det aev_100 t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have h_le_7304 : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have h_loc_14038 : P.M ≤ Fintype.card ι := derivation_basis_size_le_card w hgen aev_100
  have hPx : ∀ l, Alg_102 s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact alg_111 (alg_103 t) (by omega)
    · exact alg_111 (hw _) (by omega)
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
  have h_loc_18048 : ∀ i, Quo_100 s P.x (f' i / P.der_117 (P.x ∘ T') ^ m) := by
    intro i
    rw [complex_function_pairing i]
    obtain ⟨a, b', ha, hb', analytic_polynomial_condition_of_special_linear, hab⟩ := hf i
    obtain ⟨polynomial_differentiation, hae⟩ := aeval_tensor_retraction w ha
    obtain ⟨hb2, hbe⟩ := aeval_tensor_retraction w hb'
    let T'' : Fin n → Fin (Nat.card (coordinate_index_type w) + 1) := fun l => nonzero_coordinate_index w (T l) (htne l)
    refine ⟨aeval (support_coordinate_polynomial w) a * (∏ l, X (T'' l)) ^ m, aeval (support_coordinate_polynomial w) b',
      effective_form_bound_mono (bounded_mul_variable_product polynomial_differentiation T'' m) h_le_7304, effective_form_bound_mono hb2 (by omega), ?_, ?_⟩
    · exact fun h => analytic_polynomial_condition_of_special_linear (hbe.symm.trans h)
    · have e1 : aeval (exists_embedding_tensor_retraction w w) (aeval (support_coordinate_polynomial w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (exists_embedding_tensor_retraction w w) (aeval (support_coordinate_polynomial w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', tensor_retraction_apply]
        rw [← mul_assoc, hab]
      exact e1
  have h_le_6850 : NumberFieldProjectiveHeights.height_pair_condition_1 s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => bounded_of_variable_or_constant _⟩, ?_, h_loc_18048⟩
    · change P.M + 1 ≤ s
      omega
    · rw [h_le_7061]
      exact ht
    · intro l
      rw [h_le_7061]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have height_ratio_le : ∀ i, height_pair_condition P m 0 (f' i) :=
    valuation_basis_of_generators h_loc_24243 h_loc_16078 w hgen aev_100 t htne h_loc_6798 f h_loc_15676
  have h_loc_12721 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraic_independent_divisorial_tail h_loc_15676 (pow_ne_zero m h_loc_6798)
  rcases h_loc_12512 s P T' m f' h_le_6850 height_ratio_le h_loc_12721 F (exists_embedding_tensor_retraction w w') (specialises_diagonal_pair hspec) with hE | hH
  · exact Or.inl (exceptional_congr (fun l => h_arg_7811 F w' l) hE)
  · right
    have h0 : P.projective_height_1 (exists_embedding_tensor_retraction w w') = 0 := derivation_basis_height_bound w hgen aev_100 _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end number_field_valuation_comparison_condition

open number_field_valuation_comparison_condition in
theorem valuation_comparison_7 : number_field_valuation_comparison_condition := by
  intro h_loc_8922 h_loc_4808 h_loc_24243 h_loc_16078 A e err h_loc_12512 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_loc_15676 F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := gen_minor_coordinates_eq_top V θ hb hθ
  have h_loc_22958 : HasTrdeg_1 k V.coordinate_field_of_two_families n := has_trdeg_of_algebraic_generators t w ht hw hgen
  have denominator_mul_height_le_prod : IsTranscendenceBasis ℚ t := transcendence_basis_of_bounded_algebraicity t w ht hw hgen
  obtain ⟨aev_100⟩ := h_loc_4808 _ n (h_loc_8922 k _ n h_loc_22958)
  have h_inj_117 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have h_le_6398 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_inj_117
  obtain ⟨combine_invariant_families, h_loc_15996⟩ : ∃ combine_invariant_families : Option (Fin (V.M + 1)) → F,
      combine_invariant_families = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises_1 w combine_invariant_families := h_loc_15996 ▸ specialises_minor_coordinates V θ hb x hx hxb
  rcases projective_height_error_bound h_loc_24243 h_loc_16078 h_loc_12512 w hgen (fun l => some (T l)) ht hw f hf h_loc_15676 denominator_mul_height_le_prod aev_100
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F combine_invariant_families hspec with hE | hH
  · left
    have hyT : (fun l => combine_invariant_families (some (T l))) = fun l => x (T l) / x b := by subst h_loc_15996; rfl
    rw [hyT] at hE
    exact hE
  · right
    have h_loc_9470 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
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
    exact (div_le_div_of_nonneg_right hxy h_loc_9470.le).trans hH

end w_arith.LogarithmicHeights_1
