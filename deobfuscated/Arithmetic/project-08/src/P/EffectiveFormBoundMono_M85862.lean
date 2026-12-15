module
public import P.MvPolynomialReductionCondition_M00728
public import P.RationalPlaceNormNonneg_M58020
public import P.ResidueCongrMul_M76217
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime w_arith.V.bombieri_lang_height_hypothesis
open w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.Local_1 (rational_place_norm_nonneg_1 prime_le_rational_place_norm rational_absolute_value rational_absolute_value_eq_place)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation (residue_congr_mul valuation_bound_of_curve_expansion)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : g ≤ g') (hX : X.Pol_100 g) : X.Pol_100 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => alg_111 h (hX.size.1 j), fun l => alg_111 h (hX.size.2.1 l),
    fun i => alg_111 h (hX.size.2.2 i)⟩

private theorem separated_basis_data_mono {X : AnalyticLocalSection} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.SeparatedBasisData g u) : X.SeparatedBasisData g' u :=
  ⟨hu.1, hu.2.1, fun a i => alg_111 h (hu.2.2 a i)⟩

private theorem ht_nonneg_2 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmetic_scale_of_bound_le {X : AnalyticLocalSection} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.ArithmeticScaleConditions g e J) : X.ArithmeticScaleConditions g' e' J := by
  obtain ⟨hS, hT, h_loc_7240, h_loc_8050⟩ := hX
  have blo_104 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_loc_7240.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have lie_bracket_eq_zero_of_ne : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨polynomial_size_bounds_mono_2 hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => h_loc_8050 f (alg_111 he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' blo_104)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' blo_104)
  · exact le_trans lie_bracket_eq_zero_of_ne h_loc_7240.1
  · exact le_trans (mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (ht_nonneg_2 _)) (h_loc_7240.2 k)

private def reconstruction_field (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem separated_basis_estimate_1 {G : ℕ → ℕ} (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (aev_100 : prime_absolute_value_condition_4 G)
    {X : AnalyticLocalSection} {g n : ℕ} (hX : X.Pol_100 g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.SeparatedBasisData g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, Alg_102 g X.y (f i)) :
    Alg_102 (G (G (G g))) X.y (der_108 u f) := by
  obtain ⟨-, has_deriv_at_radial_eval, -⟩ := aev_100 X g (Fin n) u hX hu
  have hmul := exists_bihomogeneous_coordinates.1 (reconstruction_field X hX)
  have hentry : ∀ a i, Alg_102 (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : Alg_102 (G g) X.y (u a (f i)) := has_deriv_at_radial_eval a (f i) (hf i)
    have h2 : Alg_102 (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.le_iterate_of_growth 2 g)
  exact (exists_bihomogeneous_coordinates.2.1 (reconstruction_field X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem prime_power_fiber_scaling_mono {X : AnalyticLocalSection} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.PrimePowerFiberScaling g Φ) :
    X.PrimePowerFiberScaling g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => alg_111 h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem separated_basis_data_of_size {G : ℕ → ℕ} (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) :
    X.SeparatedBasisData (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem mem_domain_and_ne_zero_of_norm {K : Type} [Field K] {z : FieldValuedPoint K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < rational_place_norm w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : rational_place_norm w (0 : ℚ) = 0 := by
    rw [← rational_absolute_value_eq_place]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.val_eq_zero_of_not_mem z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.place_val_zero z, h0] at hx
    exact lt_irrefl 0 hx

private theorem cross_product_comparison {h_arg_7803 h_arg_10580 h_arg_11611 a map_polynomial_family_comp c exists_continuous_polynomial_divided_difference : ℝ} (hc : h_arg_7803 = c) (hcpos : 0 < c) (hΔ : 0 < h_arg_11611)
    (hd : 0 < exists_continuous_polynomial_divided_difference) (ha : 0 ≤ a) (hb : 0 ≤ map_polynomial_family_comp) (hR : a * map_polynomial_family_comp = h_arg_11611 * c * exists_continuous_polynomial_divided_difference) (hle : map_polynomial_family_comp ≤ h_arg_10580) :
    Real.log h_arg_7803 + Real.log h_arg_11611 ≤ Real.log h_arg_10580 + Real.log a - Real.log exists_continuous_polynomial_divided_difference := by
  subst hc
  have hpos : 0 < a * map_polynomial_family_comp := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < map_polynomial_family_comp := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem polynomial_growth_holds : polynomial_elimination_of_lift := by
  classical
  intro G G' hGG' exists_bihomogeneous_coordinates values aev_100 volume projection_mul_transport_absorb split exists_relation_nonzero_mod_residue X E Φ b r g t D v J h_le_2285 hΦ h_loc_19016 ht
    h_arg_13594 hD h_loc_17918 h_arg_14498 hvt
  have hG : Num_100 G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.iterate_le_size_add_mul hk le_rfl).trans (hGG'.2 g)
  have hX : X.Pol_100 g := h_le_2285.1
  have h_le_7478 : g ≤ G g := hG.le_iterate_of_growth 1 g
  have hg2 : g ≤ G (G g) := hG.le_iterate_of_growth 2 g
  have h_loc_20059 : X.ArithmeticScaleConditions (G g) (G (G g)) J := arithmetic_scale_of_bound_le h_le_7478 (hle 2 (by norm_num)) h_le_2285
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, h_arg_1498, hsplit⟩ := split X b r g t D v hX h_loc_19016 hD h_loc_17918 h_arg_14498 hvt
  have h_ne_zero_829 : X.z.val Δ ≠ 0 := ((values X (G g) J).2 h_loc_20059 Δ h_arg_1498).1 hΔ
  refine ⟨X.z.val Δ, h_ne_zero_829, fun w => ?_⟩
  have h_loc_13548 : X.PrimePowerFiberScaling (G g) Φ := prime_power_fiber_scaling_mono h_le_7478 hΦ
  obtain ⟨h_arg_3619, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J h_loc_20059 h_loc_13548 (separated_basis_data_of_size exists_bihomogeneous_coordinates X hX)
  obtain ⟨h_arg_5995, ⟨f, hf, hfne, h_loc_4093⟩, -⟩ := h_arg_3619 w
  obtain ⟨h_arg_4379, -⟩ := volume X E Φ (G g) (Fin r) v J h_loc_20059 h_loc_13548 (separated_basis_data_mono h_le_7478 h_arg_14498)
  obtain ⟨-, -, h_loc_9611⟩ := h_arg_4379 w
  have h_loc_10954 : ∀ k, Alg_102 g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', h_arg_4978, h_loc_1571⟩ := (projection_mul_transport_absorb X g hX).1 f h_loc_10954 hfne
  obtain ⟨τ, B, hτ, exists_normalized_moment_derivative, hdi_100⟩ := exists_relation_nonzero_mod_residue X (G g) b J f D' t h_loc_20059 h_arg_4978 h_loc_1571
    (fun i => alg_111 h_le_7478 (h_loc_10954 i)) ht (fun k => alg_111 h_le_7478 (h_arg_13594 k)) w
  have h_le_7308 : 2 ≤ G (G g) := by have := hG.add_two_le_majorant_1 (G g); omega
  have h_loc_18980 : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have h_loc_9470 : 0 < rational_place_norm w (X.z.val (der_108 (D' ∘ B) τ)) := by
    rcases (rational_place_norm_nonneg_1 w (X.z.val (der_108 (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at exists_normalized_moment_derivative
      norm_num at exists_normalized_moment_derivative
  have hdmem := mem_domain_and_ne_zero_of_norm h_loc_9470
  have hcpos : 0 < rational_place_norm w (X.z.val (der_108 X.D f)) := h_loc_4093 ▸ h_arg_5995
  have hme_104 := mem_domain_and_ne_zero_of_norm hcpos
  have h_inj_157 : Function.Injective B := by
    intro a a' idempotent_1
    by_contra eva_108
    apply hdmem.2
    unfold der_108
    exact Matrix.det_zero_of_row_eq eva_108
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, idempotent_1])
  obtain ⟨B', hB'⟩ := hsplit f D' h_arg_4978 B h_inj_157
  have local_valuation_transfer_of_variable_family := hB' τ (fun a => (hτ a).1)
  have h_loc_13017 : der_108 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at local_valuation_transfer_of_variable_family
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) local_valuation_transfer_of_variable_family.symm
  have h_loc_21702 : Alg_102 (G (G (G (G (G g))))) X.y (der_108 D τ) :=
    separated_basis_estimate_1 hG exists_bihomogeneous_coordinates aev_100 (polynomial_size_bounds_mono_2 hg2 hX) D (separated_basis_data_mono hg2 h_loc_17918) τ (hb.trans hg2)
      fun k => (hτ k).2
  have h_loc_18559 : Alg_102 (G (G (G g))) X.y (der_108 v (f ∘ B')) :=
    separated_basis_estimate_1 hG exists_bihomogeneous_coordinates aev_100 hX v h_arg_14498 (f ∘ B') hr fun k => h_loc_10954 (B' k)
  have h_loc_16329 : der_108 D τ ∈ X.z.A := h_le_2285.2.2.2 _ (alg_111 (hle 5 (by norm_num)) h_loc_21702)
  have h_exists_139 : der_108 v (f ∘ B') ∈ X.z.A :=
    h_le_2285.2.2.2 _ (alg_111 (hle 3 (by norm_num)) h_loc_18559)
  have h_mem_1382 : Δ ∈ X.z.A := h_le_2285.2.2.2 _ (alg_111 (hle 1 (by norm_num)) h_arg_1498)
  have com_102 := congrArg X.z.val local_valuation_transfer_of_variable_family
  have h_loc_1830 := X.z.A.mul_mem h_mem_1382 hme_104.1
  rw [valuation_bound_of_curve_expansion X.z (X.z.A.mul_mem h_loc_16329 h_exists_139), valuation_bound_of_curve_expansion X.z (X.z.A.mul_mem h_loc_1830 hdmem.1),
    residue_congr_mul X.z h_loc_16329 h_exists_139, residue_congr_mul X.z h_loc_1830 hdmem.1, residue_congr_mul X.z h_mem_1382 hme_104.1] at com_102
  have hR := congrArg (rational_absolute_value w) com_102
  simp only [map_pow, map_mul, rational_absolute_value_eq_place] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (rational_place_norm_nonneg_1 _ _) (rational_place_norm_nonneg_1 _ _))
    (mul_nonneg (mul_nonneg (rational_place_norm_nonneg_1 _ _) (rational_place_norm_nonneg_1 _ _)) (rational_place_norm_nonneg_1 _ _))).1 hR
  have h_lt_1169 : 0 < rational_place_norm w (X.z.val Δ) := by simpa using (rational_absolute_value w).pos h_ne_zero_829
  have h_loc_3471 := cross_product_comparison h_loc_4093 hcpos h_lt_1169 h_loc_9470 (rational_place_norm_nonneg_1 _ _) (rational_place_norm_nonneg_1 _ _) hR'
    (h_loc_9611 (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, h_loc_13017, fun k => ⟨(hτ k).1, alg_111 (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have h_le_6383 : -Real.log (rational_place_norm w (X.z.val (der_108 (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg exists_normalized_moment_derivative
    rw [Real.log_mul h_loc_18980.ne' h_loc_9470.ne'] at h
    linarith
  have h_loc_25032 : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos h_loc_18980).trans (by linarith)
  have h_loc_15787 : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.lev_100 (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold place_contribution
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have tangent_size_one_of_height_axioms : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, rational_place_norm (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have h_loc_1940 : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have hne_106 : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨h_arg_9001, hunit⟩ := hdi_100 q rfl (by omega)
      have h_diff_61 : 0 ≤ Real.log (rational_place_norm (some q) (X.z.val (der_108 (D' ∘ B) τ))) := Real.log_nonneg h_arg_9001
      by_cases h_loc_22238 : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [h_loc_22238]
        linarith
      · have hfu : ∀ i, rational_place_norm (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl h_loc_22238
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (prime_le_rational_place_norm h)
          linarith
        · have : (if ∃ k, rational_place_norm (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
