import P.CoreParameterBound_M63966

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

namespace arithmetic_height_reduction_2

private theorem effective_form_bound_mono {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem eval_nested_clear_denominators {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c x P = aeval (Sum.elim c x) P := by
  simp [eval_sum_vars, aeval_def, algebraMap_int_eq]

private theorem aeval_substitution {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = eval_sum_vars c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = eval_sum_vars c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_sum_vars]
    · rintro (k | l) <;> simp [eval_sum_vars]
  exact RingHom.congr_fun h P

private theorem pderiv_aeval_sum_inr {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = MultivariateArithmetic.exponential_integrability_inequality.subst c (pderiv (Sum.inr l)
        P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add p q hp hq =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (MultivariateArithmetic.exponential_integrability_inequality.subst c (X i)) =
        MultivariateArithmetic.exponential_integrability_inequality.subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [MultivariateArithmetic.exponential_integrability_inequality.subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [MultivariateArithmetic.exponential_integrability_inequality.subst, pderiv_X]
        · simp [MultivariateArithmetic.exponential_integrability_inequality.subst, pderiv_X, h]
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem substitution_matrix_condition {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ)
    (h : polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else eval_sum_vars c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply wed_100
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun h_loc_24619 l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun h_loc_24619 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderiv_aeval_sum_inr, aeval_substitution, mul_comm]

private theorem coordinate_span_condition {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((indexed_data_of_matrices ε x V A ν).A (.inl i))
      ((indexed_data_of_matrices ε x V A ν).ν (.inl i)) (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((indexed_data_of_matrices ε x V A ν).A (.inl i))
      ((indexed_data_of_matrices ε x V A ν).ν (.inl i)) (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [indexed_data_of_matrices, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem slice_bound_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : IndexedCoordinateData ι s s' r' S)
    (k : polynomial_family_space ι s s' r') : slice_intersection_dimension_bound (z.map f) k = f (slice_intersection_dimension_bound z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_eq_self_of_coeff_fixed {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : IndexedCoordinateData ι s s' r' S)
    (hf : ∀ k, f (slice_intersection_dimension_bound z k) = slice_intersection_dimension_bound z k) : z.map f = z := by
  cases z
  simp only [IndexedCoordinateData.map, IndexedCoordinateData.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section AnalyticLocalSection
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AnalyticLocalSection σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem split_coordinate_zero_or_one (i : ℕ) : κ.split_coordinate_poly i = 0 ∨ κ.split_coordinate_poly i = 1 := by
  unfold AnalyticLocalSection.split_coordinate_poly
  split_ifs <;> simp

omit [Fintype σ] in
private theorem coordinate_factor_ne_zero {W : ℕ} (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular_1 z W) (i : PolynomialVariable (σ ⊕ Fin r) r' r) : (κ.eval2_pderiv_sum_smul_map z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [AnalyticLocalSection.eval2_pderiv_sum_smul_map, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem weighted_pair_ne_zero {D W l' : ℕ} (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular_1 z W) : (κ.local_exponent_sum_sub_correction z D W l').1 ≠ 0 ∧ (κ.local_exponent_sum_sub_correction z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [AnalyticLocalSection.local_exponent_sum_sub_correction, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem coordinate_factor_size_bound {W : ℕ} {S : Type} [CommRing S] (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S)
    (hL : κ.valuation_weight_bound W) (i : PolynomialVariable (σ ⊕ Fin r) r' r) :
    (κ.eval2_pderiv_sum_smul_map z i).2.2.1.natAbs + (κ.eval2_pderiv_sum_smul_map z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [AnalyticLocalSection.eval2_pderiv_sum_smul_map, AnalyticLocalSection.split_coordinate_poly] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem weighted_factor_size_bound {D W l' : ℕ} {S : Type} [CommRing S] (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S)
    (hL : κ.valuation_weight_bound W) (hD : D ≤ W) :
    (κ.local_exponent_sum_sub_correction z D W l').2.2.1.natAbs + (κ.local_exponent_sum_sub_correction z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have h_loc_23654 : κ.coordinate_pow_mem_of_homogeneous_system D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold AnalyticLocalSection.coordinate_pow_mem_of_homogeneous_system
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have h_loc_2549 : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.local_exponent_sum_sub_correction z D W l').2.2.1.natAbs ≤ l' + κ.coordinate_pow_mem_of_homogeneous_system D W := by
    simp only [AnalyticLocalSection.local_exponent_sum_sub_correction]
    rcases split_coordinate_zero_or_one κ (s + r) with h | h <;> rcases split_coordinate_zero_or_one κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.local_exponent_sum_sub_correction z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [AnalyticLocalSection.local_exponent_sum_sub_correction, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end AnalyticLocalSection

private theorem polynomial_variable_card_bound {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (PolynomialVariable (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [PolynomialVariable, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem positive_and_scaled_bounds {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem finrank_span_aeval_le (hF : siegel_generator_iteration_bounds) {a : ℕ} {G G' : ℕ → ℕ}
    (hS : NumberFieldPolynomials_7.FiltrationBreakpoints.SiegelGeneratorStep a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ power_growth_bound a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨h_le_3110, h_loc_102⟩ := hS
  obtain ⟨-, -, h_loc_11455⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := h_loc_11455 G h_le_3110
  have h1 : g₀ ≤ G^[1] g := h₀.trans (h_le_3110.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h_loc_102 g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem normalized_gap_basis_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ
    s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : theta_value_entry_nonvanishing g 𝓜 I) (hg : g ≤ g') : theta_value_entry_nonvanishing g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, h_le_2620, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, effective_form_bound_mono hdl hg,
    ⟨hW.1.trans hg, fun k => effective_form_bound_mono (hW.2 k) hg⟩, fun f => ⟨(h_le_2620 f).1.trans hg, fun k =>
        effective_form_bound_mono ((h_le_2620 f).2 k) hg⟩, fun β => effective_form_bound_mono (hP β) hg⟩

private theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : tuple_height_bound_1 e r t) (he : e ≤ e') (hr : r ≤ r') : tuple_height_bound_1 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem nat_abs_single_add_le (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem elementary_weight_product_bound (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end arithmetic_height_reduction_2

open arithmetic_height_reduction_2 in
theorem arithmetic_height_reduction_1 : arithmetic_height_reduction_2 := by
  intro hC h_loc_4065 hSB h_loc_6968 h_le_5627 h_le_2615 hB hF a G G' h_loc_22189 hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ
      h0 hsr hr'
    hl' hD hW hsize hγ' hc' exists_weighted_homogeneous_monic_relation h_loc_14065 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, h_mem_2364, h_loc_15306, h_le_8493, h_loc_13604⟩ :=
      h_le_2615 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := core_parameter_bound a g
  obtain ⟨hg₀, h_le_6799, h_arg_7103⟩ := finrank_span_aeval_le hF h_loc_22189 h_loc_13604
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, exh_100, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) exh_100
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have h_loc_19600 : ∀ y : ℚ, 0 ≤ AbcStatement_1.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have h_le_2133 : 0 ≤ 𝓛.height_1 := by
    unfold PointedFieldExtension.height_1
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h_loc_19600 (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement_1.ht (Sum.elim 𝓛.c c' k) = 𝓛.height_1 + ∑ k, AbcStatement_1.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, PointedFieldExtension.height_1]
    ring
  have h_le_7674 : ∑ k, AbcStatement_1.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcStatement_1.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, hlo_136⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨h_loc_12950, h_le_4450, h_arg_326⟩ :=
    h_loc_4065 hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize h_loc_14065 (by omega) hν
  set P := pointed_extension_substitution 𝓛 ε W D l' x V A ν span
  let h_loc_9411 : Fintype P := h_loc_12950.fintype
  have h_le_5228 : card P ≤ auxiliary_monomial_count_bound (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact h_le_4450
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      Bounded_1 (pointed_extension_degree_bound (card σ + r) g W D l') n ∧ Bounded_1 (pointed_extension_degree_bound (card σ + r) g W D l') d ∧
        eval_sum_vars (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          eval_sum_vars (Sum.elim 𝓛.c c') x d * f = eval_sum_vars (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, has_matrix_derivative_at_ratio, hnd⟩ := h_arg_326 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [eval_nested_clear_denominators], by
        rw [eval_nested_clear_denominators, eval_nested_clear_denominators]; exact hnd⟩
  choose num den hnum hden h_loc_14399 hnd using hq
  have h_loc_13973 : ∀ f : P, eval_sum_vars (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (h_loc_14399 f) f.2.1
  have h_loc_22623 := hC σ γ' r g 𝓛 c' x V A hsize h_loc_14065
  have h_le_3861 := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c')
      (𝓛.e.trans Function.Embedding.inl)
    (lifted_relation_family 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => effective_form_bound_mono (h_loc_22623.1 i) (by omega))
    h_loc_22623.2 h_loc_14065.ne_zero (fun f => ⟨effective_form_bound_mono (hnum f) hb2, effective_form_bound_mono (hden f) hb2, h_loc_13973 f,
        h_loc_14399 f⟩)
  rcases h_le_3861 with hrel | ⟨h_arg_531, Φ, h_loc_13076, h_mem_1951, 𝓜, scaled_observable_family, h_arg_9367, ϑ, v, co, sym, h_loc_1323, uniform_number_field_tuple_estimate, h_loc_11712, co_mul_vec_eq_map_of_real_mul_vec, h_arg_12573, szp_100⟩
  · left
    refine arithmetic_tuple_bound_mono hrel h_le_6799 ?_
    rw [hsum]
    simpa only [add_zero] using positive_and_scaled_bounds (K := G g₀) (K' := G' g)
        (Y := 0) h_le_2133 hΛ le_rfl h_le_7674 h_arg_7103
  right
  have h_exists_135 : vanishes_on_ideal (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials scaled_observable_family) scaled_observable_family :=
      fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := szp_100 ℚ scaled_observable_family _ ϑ v h_exists_135 h_loc_11712
  have wed_100 : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [h_loc_1323.1, co_mul_vec_eq_map_of_real_mul_vec] at h
    apply mul_left_cancel₀ (h_loc_14399 f)
    rw [mul_comm, h, hnd f]
  let z := indexed_data_of_matrices ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := h_loc_14065.ne_zero
  let split_two_indices : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have h_loc_19636 : ∀ k, (split_two_indices (slice_intersection_dimension_bound z k)).elim 0 v = slice_intersection_dimension_bound z k := by
    intro k
    by_cases hk : slice_intersection_dimension_bound z k ∈ P
    · simp only [split_two_indices, dite_eq_left hk, Option.elim_some]
      exact wed_100 ⟨_, hk⟩
    · simp only [split_two_indices, dite_eq_right hk, Option.elim_none]
      by_contra eva_108
      exact hk ⟨Ne.symm eva_108, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.exists_valuation_adapted_coordinates z ∨ (∃ i, y = κ.subset_coordinate_polynomial z i) ∨ y = (κ.local_exponent_sum_sub_correction z D W l').1 / (κ.local_exponent_sum_sub_correction z D W l').2.1 ∨
        ∃ i, y = (κ.eval2_pderiv_sum_smul_map z i).1 / (κ.eval2_pderiv_sum_smul_map z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have h_loc_7455 : {κ : AnalyticLocalSection σ s 𝓛.s r | κ.Regular_1 z W}.Finite :=
    (h_loc_6968 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : AnalyticLocalSection σ s 𝓛.s r | κ.Regular_1 z W}
  let h_loc_24813 : Fintype ψ := h_loc_7455.fintype
  have hgmem : ∀ κ : ψ, (κ.1.local_exponent_sum_sub_correction z D W l').1 / (κ.1.local_exponent_sum_sub_correction z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (weighted_pair_ne_zero (D := D) (l' := l') κ.1 z hx κ.2).1
      (weighted_pair_ne_zero (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have h_loc_4937 : ∀ (κ : ψ) i, (κ.1.eval2_pderiv_sum_smul_map z i).1 ≠ 0 → (κ.1.eval2_pderiv_sum_smul_map z i).1 / (κ.1.eval2_pderiv_sum_smul_map z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (coordinate_factor_ne_zero κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : LaurentExponentData Φ (Bool × Bool) ψ (PolynomialVariable (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.local_exponent_sum_sub_correction z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.local_exponent_sum_sub_correction z D W l').2.2.2),
      fun κ i => if h : (κ.1.eval2_pderiv_sum_smul_map z i).1 = 0 then none else
        some (sym ⟨_, h_loc_4937 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.eval2_pderiv_sum_smul_map z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.eval2_pderiv_sum_smul_map z i).2.2.2)⟩
  let 𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map split_two_indices, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.eval2_pderiv_sum_smul_map z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.eval2_pderiv_sum_smul_map z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, h_loc_4937 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.eval2_pderiv_sum_smul_map z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.eval2_pderiv_sum_smul_map z i).2.2.2) := fun κ i h => dite_eq_right h
  have h_loc_15201 : 𝒩.name.map (fun o => o.elim 0 v) = indexed_data_of_matrices ε x V A ν :=
    map_eq_self_of_coeff_fixed (fun y => (split_two_indices y).elim 0 v) z h_loc_19636
  have h_loc_8030 : PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := exists_weighted_homogeneous_monic_relation
      point := h_loc_14065
      normal := hN.1
      names := h_loc_15201
      named := by
        intro k φ hk
        have hk' : split_two_indices (slice_intersection_dimension_bound z k) = some φ := (slice_bound_map split_two_indices z k).symm.trans hk
        by_cases h : slice_intersection_dimension_bound z k ∈ P
        · rw [show split_two_indices (slice_intersection_dimension_bound z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show split_two_indices (slice_intersection_dimension_bound z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, h_loc_14065.jacobian_ne_zero, Or.inr (Or.inl rfl)⟩, wed_100 _⟩
      etale := ⟨.inr ⟨_, substitution_matrix_condition 𝓛.c 𝓛.e 𝓛.R _ h_loc_14065.etale, Or.inr (Or.inr (Or.inl rfl))⟩, wed_100 _⟩
      span := ⟨.inr ⟨_, coordinate_span_condition ε x h_loc_14065.ne_zero V A ν span hlo_136,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, wed_100 _⟩
      index_property := fun κ => κ.2.1
      factorial_smul_alternating_expansion := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, wed_100 _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, wed_100 _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.eval2_pderiv_sum_smul_map z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      torsion_subgroup_reduction := by
        intro κ
        have hg := weighted_pair_ne_zero (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.local_exponent_sum_sub_correction z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.local_exponent_sum_sub_correction z D W l').1
          rw [wed_100]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.eval2_pderiv_sum_smul_map z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.eval2_pderiv_sum_smul_map z i).2.1 * v (sym ⟨_, h_loc_4937 κ i h⟩) = (κ.1.eval2_pderiv_sum_smul_map z i).1
            rw [wed_100]
            exact mul_div_cancel₀ _ (coordinate_factor_ne_zero κ.1 z hx κ.2 i) }
  refine ⟨h_arg_531, Φ, ψ, h_loc_13076, h_mem_1951, h_loc_24813, 𝓜, ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials scaled_observable_family, scaled_observable_family, h_arg_9367 ∘ Sum.inl, 𝒩, ϑ, v,
      normalized_gap_basis_mono uniform_number_field_tuple_estimate h_le_6799,
    ?_, h_exists_135, ?_, ?_, h_loc_11712, ?_, h_loc_15201, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ monomial_count_bound_1 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (h_loc_6968 σ s 𝓛.s r W).1).trans (h_loc_6968 σ s 𝓛.s r W).2
      have hE := polynomial_variable_card_bound (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, h_loc_15306, hg₀]
    · exact (nat_abs_single_add_le _ _ _ _ j).trans ((weighted_factor_size_bound κ.1 z κ.2.1 hD).trans (h_le_8493.trans hg₀))
    · by_cases h : (κ.1.eval2_pderiv_sum_smul_map z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (nat_abs_single_add_le _ _ _ _ j).trans ((coordinate_factor_size_bound κ.1 z κ.2.1 i).trans
          ((elementary_weight_product_bound W D l' (card σ + r)).trans (h_le_8493.trans hg₀)))
  ·
    intro k
    refine (h_loc_1323.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using positive_and_scaled_bounds (K := G g₀) (K' := G' g)
        (Y := 0) h_le_2133 hΛ le_rfl h_le_7674 h_arg_7103
  ·
    intro S _ c'' T Θ v' h_loc_2521 h_loc_14615
    obtain ⟨hT, hq', h_arg_8866⟩ := szp_100 S c'' T Θ v' h_loc_2521 h_loc_14615
    have hbound : 2 * (reconstruction_degree_sum_bound (card σ + r) g W D l' + 1) *
        (card P * pointed_extension_degree_bound (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) h_mem_2364
    exact h_le_5627 σ γ' h_arg_531 Φ ψ P s r r' δ g (pointed_extension_degree_bound (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials scaled_observable_family) c' h_arg_9367 x V A ν
      v num den co sym uniform_number_field_tuple_estimate.1 co_mul_vec_eq_map_of_real_mul_vec h_loc_8030 (fun f =>
          ⟨hnum f, hden f, h_loc_14399 f, by rw [wed_100]; exact hnd f⟩)
      S c'' T Θ v' h_loc_2521 h_loc_14615 (fun i => congrFun hT i) hq'
          (fun h hh h0 => h_arg_8866 h (effective_form_bound_mono hh hbound) h0)
  ·
    intro f
    refine (h_arg_12573 f).trans ?_
    rw [hsum]
    exact positive_and_scaled_bounds h_le_2133 hΛ (Finset.sum_nonneg fun l _ => h_loc_19600 (x l)) h_le_7674 h_arg_7103
end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
