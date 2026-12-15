module
public import P.LevelLeOfParameterSubset_M89751
public import P.TwoSidedPhaseProductIdentity_M30291
public import P.FgTopOfPolynomialReconstruction_M90978
public import P.IsIntegralOfMemSubalgebra_M77689

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction

namespace valuation_ring_integrality_condition

theorem bounded_monomial_one_2 {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : Bounded_1 g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem degree_coeff_bound_variable {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : Bounded_1 g (X i : MvPolynomial σ ℤ) :=
  bounded_monomial_one_2 (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem bounded_of_variable_or_constant {σ : Type} {g : ℕ} : Bounded_1 g (1 : MvPolynomial σ ℤ) :=
  bounded_monomial_one_2 (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem bounded_prod_variable_pow {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : Bounded_1 g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine bounded_monomial_one_2 (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem log_jacobian_eq_det_mul_prod_inv (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    FieldExtensionData.der_117 d w = exists_section_derivative_matrix d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [FieldExtensionData.der_117, exists_section_derivative_matrix]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem derivation_jacobian_smul (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    FieldExtensionData.der_117 (fun j => c j • d j) w = (∏ j, c j) * FieldExtensionData.der_117 d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [FieldExtensionData.der_117]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem derivation_jacobian_chain_rule (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', exists_section_derivative_matrix d u' = exists_section_derivative_matrix D' u' * exists_section_derivative_matrix d ξ) (w : Fin n → M) :
    FieldExtensionData.der_117 d w =
      FieldExtensionData.der_117 (fun j => ξ j • D' j) w * FieldExtensionData.der_117 d ξ := by
  rw [derivation_jacobian_smul, log_jacobian_eq_det_mul_prod_inv, log_jacobian_eq_det_mul_prod_inv, log_jacobian_eq_det_mul_prod_inv,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(exists_section_derivative_matrix D' w * exists_section_derivative_matrix d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem derivation_jacobian_base_change {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.aev_100 j a)) (u : Fin P.n → P.K) :
    FieldExtensionData.der_117 D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.der_117 u) := by
  simp only [FieldExtensionData.der_117, Pair.der_117]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem aeval_int_comp_ring_hom {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mul_pow_mul_inv_cancel {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem inv_mul_pow_identity {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem inv_mul_pow_eq_mul_div_pow {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem alg_size_mul_inverse_monomial {a : ℕ} {G : ℕ → ℕ} (hG : SublatticeShiftAndTailConditions a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : admissible_pair_indices a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : Alg_102 g (P.x ∘ T) x) :
    Alg_102 (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, Alg_102 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.alg_size_arithmetic E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, Alg_102 (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact alg_111 (hG.le_iterate_of_growth 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have exists_weighted_homogeneous_monic_relation : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.scaled_span_pow_mul_mem g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.lev_100 g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, degree_coeff_bound_variable none h1, bounded_prod_variable_pow _ some e exists_weighted_homogeneous_monic_relation, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end valuation_ring_integrality_condition

open valuation_ring_integrality_condition in
theorem valuation_ring_condition_9 : LogarithmicHeights_1.valuation_ring_integrality_condition := by
  classical
  intro lift projection_mul_transport_absorb pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨h_loc_24806, h_loc_10976, he, ht, hb, ⟨i₀, hi₀⟩, height_ratio_le⟩ := hL
  have hG := hS.1
  let E₀ : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.alg_size_arithmetic E₀
  have hg1 : g ≤ G g := hG.le_iterate_of_growth 1 g
  have hg2 : G g ≤ G (G g) := hG.le_iterate_of_growth 1 (G g)
  have hτ : ∀ c, Alg_102 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, Alg_102 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', Alg_102 (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (alg_111 hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have pri_105 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set WeightedPullbackData := b i * P.der_117 (P.x ∘ T) ^ e with h_loc_2998
  have h_loc_21573 : Alg_102 (G (G g)) (P.x ∘ T) WeightedPullbackData := by
    rw [h_loc_2998, jacobian_eq_prod_inv h_loc_10976]
    exact alg_size_mul_inverse_monomial hG hT he (hb i)
  have h_mem_1880 : P.der_117 (P.x ∘ T) ≠ 0 := by
    rw [jacobian_eq_prod_inv h_loc_10976]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have h_ne_zero_1017 : WeightedPullbackData ≠ 0 := mul_ne_zero pri_105 (pow_ne_zero _ h_mem_1880)
  obtain ⟨O', h_loc_12522⟩ := log_derivative_unit_det_criterion.MatrixNormConvexity.exists_valuation_subring_algebraic_closure O
  have h_loc_17789 := log_derivative_unit_det_criterion.MatrixNormConvexity.transcendence_basis_in_algebraic_closure h_loc_24806
  choose D hD using fun j => lift P.K (P.aev_100 j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, h_loc_12522]
    exact hO.1 q
  have h_loc_16134 : rational_derivation_coordinate_condition D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, h_loc_10976 j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, h_loc_16003, h_arg_10736, h_loc_7541, h_mem_1190, h_arg_8978⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' h_loc_17789 hT.2.1
  obtain ⟨h_mem_547, p, hp, wed_100⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' h_loc_17789.1 h_loc_16134 h_loc_16003
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace wed_100 : O'.valuation (FieldExtensionData.der_117 D ξ) ≤ O'.valuation (φ (P.der_117 u)) :=
    wed_100.trans_eq (congrArg _ ((congrArg (FieldExtensionData.der_117 D)
      (funext fun l => aeval_int_comp_ring_hom φ (P.x ∘ T) (p l))).trans (derivation_jacobian_base_change D hD u)))
  have h_loc_2086 : exists_section_derivative_matrix D ξ ≠ 0 := fun h => h_mem_547 (by rw [log_jacobian_eq_det_mul_prod_inv, h, zero_mul])
  obtain ⟨h_arg_302, D', hD', hchain⟩ := (projection_mul_transport_absorb _ P.n D ξ).2 h_loc_2086
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have h_loc_11697 : ∀ w, FieldExtensionData.der_117 D w = FieldExtensionData.der_117 E w * FieldExtensionData.der_117 D ξ :=
    derivation_jacobian_chain_rule D D' ξ h_arg_302.ne_zero hchain
  have h_exists_5 : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => h_arg_8978 (E j) (h_exists_5 j)
  have h_loc_8718 : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → Alg_102 m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => h_mem_1190 _ ((log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff
      (L := AlgebraicClosure P.K) _ _ _).2 (alg_111 hm hx)) hmem
  have h_loc_6149 : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → Alg_102 m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff
      (L := AlgebraicClosure P.K) _ _ _).2 (alg_111 hm hx))
  set Lt := FieldExtensionData.der_117 E y with h_le_7039
  have h_loc_22373 : IsIntegral R Lt := by
    rw [h_le_7039]
    unfold FieldExtensionData.der_117
    exact is_integral_det R _ fun k j => h_loc_6149 j (P.x (T k)) (G g) hg2 (hτ k)
  have h_le_8109 : FieldExtensionData.der_117 D y = φ (P.der_117 (P.x ∘ T)) :=
    derivation_jacobian_base_change D hD (P.x ∘ T)
  set h_loc_15157 := FieldExtensionData.der_117 D ξ
  have h_loc_7993 : φ (b i) ≠ 0 := (map_ne_zero φ).2 pri_105
  have h_ne_zero_213 : φ WeightedPullbackData ≠ 0 := (map_ne_zero φ).2 h_ne_zero_1017
  set ρ := (φ (b i) * h_loc_15157 ^ e)⁻¹ with hρ
  have h_loc_3534 : φ WeightedPullbackData * ρ = Lt ^ e := by
    rw [hρ, h_loc_2998, map_mul, map_pow, ← h_le_8109, h_loc_11697 y]
    exact mul_pow_mul_inv_cancel _ _ _ e h_loc_7993 h_mem_547
  have h_mem_595 : ρ ∈ O' := by
    by_cases hψ : WeightedPullbackData⁻¹ ∈ O
    · have h : ρ = φ WeightedPullbackData⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← h_loc_3534, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_213, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((h_loc_12522 _).2 hψ)
        (O'.pow_mem (log_derivative_unit_det_criterion.finite_family_submodule_condition.mem_of_integral_fraction O' R h_loc_7541 h_loc_22373) e)
    have h_mem_1287 : WeightedPullbackData ∈ O := by simpa using (O.mem_or_inv_mem WeightedPullbackData⁻¹).resolve_left hψ
    have h_mem_2352 : φ WeightedPullbackData ∈ R := h_loc_8718 WeightedPullbackData _ le_rfl h_loc_21573 ((h_loc_12522 _).2 h_mem_1287)
    by_cases hint : IsIntegral R ρ
    · exact log_derivative_unit_det_criterion.finite_family_submodule_condition.mem_of_integral_fraction O' R h_loc_7541 hint
    exfalso
    have h_loc_1068 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      algebraic_of_basis_or_inv_mem h_loc_17789 R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (h_loc_8718 _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_loc_8718 _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, h_arg_2411, h_arg_14744, h_arg_1348, h_loc_9427⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ WeightedPullbackData) ρ hT.1 (fg_top_of_polynomial_reconstruction P) inferInstance h_loc_1068 h_arg_10736 (fun j => (hRE j).1) h_mem_2352 h_ne_zero_213
      (fun j => h_loc_6149 j WeightedPullbackData _ le_rfl h_loc_21573) (by rw [h_loc_3534]; exact h_loc_22373.pow e) hint
    have hcont : rationals_and_tuple_mem_valuation_subring (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_arg_14744 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_arg_14744 _ (h_loc_8718 _ g (hg1.trans hg2) (ht j) ((h_loc_12522 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := height_ratio_le _ h_arg_2411 hcont
    set a' := b i' * P.der_117 u' ^ e with ha'
    have h_lt_1251 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_mem_2501 : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_lt_1251, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_loc_12721 : φ (b i' / b i) ∈ O₁ := by
      refine h_arg_14744 _ (h_loc_8718 _ _ le_rfl (hquot i i') ((h_loc_12522 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have h_cont_51 : FieldExtensionData.der_117 E (fun l => φ (u' l)) ∈ O₁ := by
      unfold FieldExtensionData.der_117
      exact two_sided_phase_product_identity O₁ _ fun k j => h_loc_9427 j (u' k)
    have h1 : φ (P.der_117 u') = FieldExtensionData.der_117 E (fun l => φ (u' l)) * h_loc_15157 := by
      rw [← h_loc_11697]
      exact (derivation_jacobian_base_change D hD u').symm
    have h_loc_8312 : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul h_lt_1251)
    have h_loc_3103 : FieldExtensionData.der_117 E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.der_117 u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul h_lt_1251)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * FieldExtensionData.der_117 E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact inv_mul_pow_identity _ _ _ _ e h_loc_8312 h_loc_3103
    exact h_arg_1348 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_loc_12721 (O₁.pow_mem h_cont_51 e)) h_mem_2501)
  have h_ne_zero_521 : P.der_117 u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at wed_100
    exact h_mem_547 wed_100
  have log_height_le_of_size_bound : ∀ l, Alg_102 (G' g) (P.x ∘ T) (u l) := by
    intro l
    set finite_sequence_average := G (G (G g))
    have h4 : finite_sequence_average * finite_sequence_average + finite_sequence_average ≤ G^[4] g := by
      have h := hG.add_mul_le_iterate (x := finite_sequence_average) (y := finite_sequence_average) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have h_le_2088 : G g ≤ finite_sequence_average * finite_sequence_average + finite_sequence_average := le_trans (hG.le_iterate_of_growth 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (finite_sequence_average * finite_sequence_average + finite_sequence_average) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => alg_111 h_le_2088 (hτ c))
      ⟨p l, 1, hp l, bounded_of_variable_or_constant, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact alg_111 ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨log_height_le_of_size_bound, h_ne_zero_521⟩, ?_⟩
  have eva_108 : b i * P.der_117 u ^ e ≠ 0 := mul_ne_zero pri_105 (pow_ne_zero _ h_ne_zero_521)
  have h_mem_1936 : h_loc_15157 / φ (P.der_117 u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ wed_100 zero_le
  rw [Valuation.one_le_val_iff _ eva_108, O.valuation_le_one_iff, ← h_loc_12522, map_inv₀, map_mul, map_pow,
    inv_mul_pow_eq_mul_div_pow _ _ h_loc_15157 e h_mem_547]
  exact O'.mul_mem _ _ h_mem_595 (O'.pow_mem h_mem_1936 e)

end w_arith.LogarithmicHeights_1
