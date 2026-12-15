module
public import P.MvPolynomialReductionCondition_M00728
import P.PrimeAbsOfIntegralityAndExtensionLaws_M12080
import P.AbsoluteValueBoundNonneg_M37978
import P.ResidueCongrMul_M76217
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime w_arith.Variants_1.residue_model_polynomial_vector_condition
open w_arith.V.weighted_order_bound (rational_place_norm etale_solution_of_coarsening)
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (AbsoluteValueExtensionLaws exists_alg_closed_valuation_extension)
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent exists_joint_modular_model)
open w_arith.V.weighted_order_bound.MatrixImplicationChain.Order (subset_coordinate_term witness_monomial_polynomial)

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P)
    (hab : a ≤ b) : Bounded_1 b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : Alg_102 a y x) (hab : a ≤ b) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hb hab, hz⟩

private theorem polynomial_size_bounds_mono_2 (X : AnalyticLocalSection) {a b : ℕ} (hX : X.Pol_100 a) (hab : a ≤ b) : X.Pol_100 b := by
  have h : Sized_1 a X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => alg_111 (h.size.1 j) hab,
    fun l => alg_111 (h.size.2.1 l) hab, fun i => alg_111 (h.size.2.2 i) hab⟩

private theorem ht_nonneg_of_number_field (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmetic_scale_of_bound_le (X : AnalyticLocalSection) {g g' e e' : ℕ} {J : ℝ} (hX : X.ArithmeticScaleConditions g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.ArithmeticScaleConditions g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨blo_104, hc⟩, hgen⟩ := hX
  have h_loc_16021 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) blo_104
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have lie_bracket_eq_zero_of_ne : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨polynomial_size_bounds_mono_2 X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' h_loc_16021),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' h_loc_16021)⟩, ⟨lie_bracket_eq_zero_of_ne.trans blo_104,
    fun k => le_trans (mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (ht_nonneg_of_number_field _)) (hc k)⟩,
    fun f hf => hgen f (alg_111 hf he)⟩

private theorem prime_power_fiber_scaling_mono (X : AnalyticLocalSection) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.PrimePowerFiberScaling a Φ)
    (hab : a ≤ b) : X.PrimePowerFiberScaling b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => alg_111 (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem separated_basis_data_mono (X : AnalyticLocalSection) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (wed_100 : X.SeparatedBasisData a v) (hab : a ≤ b) : X.SeparatedBasisData b v :=
  ⟨wed_100.1, wed_100.2.1, fun c i => alg_111 (wed_100.2.2 c i) hab⟩

private def section_field (X : AnalyticLocalSection) (hind : AlgebraicIndependent ℚ X.y) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem alg_of_size_mul_inv {G : ℕ → ℕ} (hs : Pol_100.EquivariantRadialContraction G) (X : AnalyticLocalSection)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : Alg_102 d X.y a)
    (hb : Alg_102 d X.y b) :
    Alg_102 (G d) X.y (a * b) ∧ Alg_102 (G d) X.y a⁻¹ ∧
      Alg_102 (G d) X.y 0 ∧ Alg_102 (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (section_field X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem alg_of_size_div {G : ℕ → ℕ} (hs : Pol_100.EquivariantRadialContraction G) (h_loc_21843 : Num_100 G) (X : AnalyticLocalSection)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : Alg_102 d X.y a)
    (hb : Alg_102 d X.y b) : Alg_102 (G (G d)) X.y (a / b) := by
  have hi := (alg_of_size_mul_inv hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (alg_of_size_mul_inv hs X hind (alg_111 ha (h_loc_21843.weight_lt_of_boundary_bound d).le) hi).1

private theorem alg_of_size_det {G : ℕ → ℕ} (hs : Pol_100.EquivariantRadialContraction G) (X : AnalyticLocalSection)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, Alg_102 d X.y (M a b)) : Alg_102 (G d) X.y M.det :=
  (hs.2.1 (section_field X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem matrix_entry_size_bound {G : ℕ → ℕ} (hs : Pol_100.EquivariantRadialContraction G) (h_loc_21843 : Num_100 G) (X : AnalyticLocalSection)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, Alg_102 d X.y (M a b)) (a b : Fin r) : Alg_102 (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (h_loc_21843.weight_lt_of_boundary_bound d).le
  obtain ⟨-, -, h0, h1⟩ := alg_of_size_mul_inv hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, Alg_102 (G d) X.y (M p q) := fun p q => alg_111 (hM p q) hd
  have height_bihomogeneous_le : ∀ p q, Alg_102 (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := alg_of_size_det hs X hind (hr.trans hd) _ height_bihomogeneous_le
  have dif_105 := alg_of_size_det hs X hind (hr.trans hd) M hM'
  have hinv := (alg_of_size_mul_inv hs X hind dif_105 dif_105).2.1
  have := (alg_of_size_mul_inv hs X hind hinv (alg_111 hadj (h_loc_21843.weight_lt_of_boundary_bound _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem bounded_prod_variable_pow {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    Bounded_1 d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem alg_size_monomial_product {G : ℕ → ℕ} (hs : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) {n d : ℕ}
    (t : Fin n → E.K) (exc_101 : ∀ j, t j ≠ 0) (htd : ∀ j, Alg_102 d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    Alg_102 (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have eva_108 : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (exc_101 j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, bounded_prod_variable_pow Finset.univ id p hp, bounded_prod_variable_pow Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using eva_108
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem separated_basis_estimate {G : ℕ → ℕ} (h_loc_15247 : algebraic_size_bound_for_derivations G) (X : AnalyticLocalSection) {L e r m : ℕ}
    (log_height_le_of_size_bound : X.Pol_100 L) (h_loc_22077 : m ≤ L) (h_loc_23519 : G L ≤ e) (hgen : point_complexity_bound e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (wed_100 : X.SeparatedBasisData L v) {x : X.K} (hx : Alg_102 L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, exists_eventual_affine_exponent (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (alg_111 (h_loc_15247 X L n (v ∘ a) x log_height_le_of_size_bound (hn.trans h_loc_22077)
    (fun b => ⟨wed_100.1 (a b), fun i => wed_100.2.2 (a b) i⟩) hx) h_loc_23519)

private theorem subset_term_specialization {K : Type} [Field K] (z : FieldValuedPoint K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    subset_coordinate_term t k T ∈ z.A ∧
      z.val (subset_coordinate_term t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold subset_coordinate_term
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [AlgebraicComputation.has_value_at_prod z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact AlgebraicComputation.valuation_bound_of_curve_expansion z (ht j) k
  · exact AlgebraicComputation.val_100 z

private theorem witness_monomial_specialization {K : Type} [Field K] (z : FieldValuedPoint K ℚ) (hz : ChartedDeformationData z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    witness_monomial_polynomial t k T b ∈ z.A ∧ z.val (witness_monomial_polynomial t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold witness_monomial_polynomial
  have hinv := fun j => AlgebraicComputation.map_inv_of_mem z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [AlgebraicComputation.has_value_at_prod z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [AlgebraicComputation.valuation_bound_of_curve_expansion z (hinv j).1, (hinv j).2]
  · exact AlgebraicComputation.valuation_bound_of_curve_expansion z (ht j) _

private theorem map_matrix_mul_3 {K : Type} [Field K] (z : FieldValuedPoint K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [AlgebraicComputation.place_val_linear_combination z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => AlgebraicComputation.residue_congr_mul z (hA i l) (hB l j)

private theorem effective_height_bound_pos (μ : ℝ) (w : Option Nat.Primes) : 0 < EffectiveHeightBounds.bound μ w := by
  cases w <;> simp [EffectiveHeightBounds.bound, Real.exp_pos]

private theorem height_bound_shift (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    EffectiveHeightBounds.bound (-Λ) w ^ m * EffectiveHeightBounds.bound μ w = EffectiveHeightBounds.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [EffectiveHeightBounds.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [EffectiveHeightBounds.bound]

private theorem finite_support_log_sum_le_height (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (rational_place_norm w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (rational_place_norm w x)) ≤ ht x := by
  obtain ⟨com_102, -, height_bound_prod⟩ := exists_finsupp_finite_place_exponents
  obtain ⟨hfin, hsum, hle⟩ := height_bound_prod x hx
  have hpos : ∀ w, 0 < rational_place_norm w x := fun w => by rw [← com_102]; exact (exists_alg_closed_valuation_extension w).pos hx
  have key : ∀ w, Real.log (max 1 (rational_place_norm w x)) =
      (Real.log (rational_place_norm w x) + |Real.log (rational_place_norm w x)|) / 2 := by
    intro w
    rcases le_total (rational_place_norm w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (rational_place_norm w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (rational_place_norm w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (rational_place_norm w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem polynomial_elimination_condition_holds_5 : coefficient_condition_of_degree_and_support := by
  intro exists_finsupp_finite_place_exponents leading G G' hG hs com_102 has_deriv_at_radial_eval hvol h_loc_15247 h_loc_23654 X E Φ r n k m g v i y Λ η J h_le_2285 hΦ
    hme_109 h_le_3398 h_arg_6963 h_loc_24452 hy hei_109 eva_108
  classical
  have h_loc_21843 : Num_100 G := hG.1
  have h_loc_9611 : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => h_loc_21843.iterate_le_size_add_mul h le_rfl
  have log_height_le_of_size_bound : X.Pol_100 g := h_le_2285.1
  have hind : AlgebraicIndependent ℚ X.y := (log_height_le_of_size_bound : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (log_height_le_of_size_bound : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w).card_le; omega
  have hgen : point_complexity_bound (G' g) X.y X.z := h_le_2285.2.2.2
  have h_le_7305 : ∀ j ≤ 98, X.ArithmeticScaleConditions (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    arithmetic_scale_of_bound_le X h_le_2285 (h_loc_21843.le_iterate_of_growth j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact h_loc_9611 _ (by omega))
  have h_loc_5716 : X.ArithmeticScaleConditions g (G g) J := h_le_7305 0 (by omega)
  have h_ne_zero_223 := has_deriv_at_radial_eval X g (Fin r) v log_height_le_of_size_bound hme_109
  have hrs : r ≤ X.s := by simpa using h_ne_zero_223.1
  set t : Fin n → X.K := X.T ∘ i with h_arg_10601
  have h_mem_683 : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have exc_101 : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (h_mem_683 j)
  have polynomial_growth_of_matrix_bounds : ∀ j, Alg_102 g X.y (t j) := fun j => hΦ.1.2 _ (h_mem_683 j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have h_ne_zero_674 : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((com_102 X g J).2 h_loc_5716 (t j) (polynomial_growth_of_matrix_bounds j)).1 (exc_101 j)
  have hnk : n * k ≤ G^[1] g := h_loc_21843.mat_101 (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have h_loc_13956 : ∀ j, Alg_102 (G^[1] g) X.y (t j) := fun j =>
    alg_111 (polynomial_growth_of_matrix_bounds j) (h_loc_21843.le_iterate_of_growth 1 g)
  have h_loc_13865 : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      Alg_102 (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    alg_111 (alg_size_monomial_product hs (section_field X hind) t exc_101 h_loc_13956 p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have h_loc_5328 : ∀ b : Fin n → Fin k, Alg_102 (G^[7] g) X.y (exists_joint_modular_model t b) := fun b => by
    have := h_loc_13865 (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [exists_joint_modular_model] using this
  have h_loc_16782 : ∀ T : Finset (Fin n), Alg_102 (G^[7] g) X.y (subset_coordinate_term t k T)⁻¹ := fun T => by
    have := h_loc_13865 (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = subset_coordinate_term t k T := by
      unfold subset_coordinate_term
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have h_loc_18242 : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      Alg_102 (G^[7] g) X.y (witness_monomial_polynomial t k T b) := fun T b => by
    have := h_loc_13865 (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = witness_monomial_polynomial t k T b := by
      unfold witness_monomial_polynomial
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, Alg_102 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    alg_of_size_div hs h_loc_21843 X hind (h_ne_zero_223.2.1 a f (hΦ.1.2 f hf))
      (alg_111 (hΦ.1.2 f hf) (h_loc_21843.weight_lt_of_boundary_bound g).le)
  have padic_lie_comparison_2 : G^[7] g ≤ G' g := h_loc_9611 7 (by norm_num)
  have h_mem_2490 : g ≤ G^[7] g := h_loc_21843.le_iterate_of_growth 7 g
  have h_mem_1379 : ∀ x, Alg_102 (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (alg_111 hx padic_lie_comparison_2)
  have h_loc_14303 : X.Pol_100 (G^[7] g) := polynomial_size_bounds_mono_2 X log_height_le_of_size_bound h_mem_2490
  have h_loc_21285 : X.SeparatedBasisData (G^[7] g) v := separated_basis_data_mono X hme_109 h_mem_2490
  have polynomial_matrix_identity : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_loc_7829 : ∀ {x : X.K}, Alg_102 (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      exists_eventual_affine_exponent (v ∘ a) x ∈ X.z.A := fun hx =>
    separated_basis_estimate h_loc_15247 X h_loc_14303 (by omega) (by rw [polynomial_matrix_identity]; exact h_loc_9611 8 (by norm_num)) hgen v h_loc_21285 hx
  obtain ⟨e, he, h_loc_20222⟩ := h_loc_24452
  obtain ⟨I, hI⟩ := w_arith.V.weighted_order_bound.MatrixImplicationChain.Order.exists_nonzero_tensor_transform e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b))) eva_108
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b))
    with hθ
  have h_ne_zero_1249 : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => witness_monomial_polynomial t k p.1 p.2
  have h_loc_14249 : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (h_loc_21843.mat_101 (i := 1) (h_loc_21843.two_pow_succ_le_of_scale_separation (i := 0) (by simp; omega))
      (h_loc_21843.pow_le_span_bounded_monomials (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', h_analytic_55, hsub, hlo_148⟩ := h_loc_23654 X E Φ S r m (G^[7] g) v J (h_le_7305 7 (by norm_num))
    (prime_power_fiber_scaling_mono X hΦ h_mem_2490) h_loc_21285 ⟨h_loc_14249, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact h_loc_18242 p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, h_loc_14115, -, -⟩ := hvol X E Φ g (Fin r) v J h_loc_5716 hΦ hme_109
  obtain ⟨hv', h_loc_13710, -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [polynomial_matrix_identity]; exact h_le_7305 8 (by norm_num)) h_analytic_55
    (separated_basis_data_mono X hme_109 (by rw [polynomial_matrix_identity]; exact h_loc_21843.le_iterate_of_growth 8 g))
  refine ⟨Φ', prime_power_fiber_scaling_mono X h_analytic_55 (by rw [polynomial_matrix_identity]; exact h_loc_9611 8 (by norm_num)), hsub, ?_⟩
  have h_loc_5752 : ∀ w x, exists_alg_closed_valuation_extension w x = rational_place_norm w x := exists_finsupp_finite_place_exponents.1
  have finite_matrix_condition_of_modular : ∀ w x, 0 ≤ rational_place_norm w x := fun w x => by rw [← h_loc_5752]; exact (exists_alg_closed_valuation_extension w).nonneg _
  let localize_at_element : Option Nat.Primes → ℝ := fun w => X.local_derivation_bound_1 E Φ v w ^ 2 ^ m
  let h_prime_8 : Option Nat.Primes → ℝ := fun w =>
    X.local_derivation_bound_1 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (rational_place_norm w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (rational_place_norm w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < localize_at_element w ∧ 0 < h_prime_8 w ∧ rational_place_norm w θ * localize_at_element w ≤
      etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        EffectiveHeightBounds.bound (k * J - m * Λ) w ^ 1 * h_prime_8 w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, h_loc_15807, hW⟩ := hlo_148 w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with h_arg_10249
    have h_loc_24520 : ∀ p q, Alg_102 (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have h_loc_8477 : Mf⁻¹ = C := Matrix.inv_eq_left_inv h_loc_15807
    have h_loc_163 : ∀ p q, Alg_102 (G^[7] g) X.y (C p q) := fun p q => by
      rw [← h_loc_8477]
      have := matrix_entry_size_bound hs h_loc_21843 X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (h_loc_21843.le_iterate_of_growth 3 g)) Mf h_loc_24520 p q
      rwa [← Function.iterate_add_apply] at this
    have h_mem_252 : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      h_mem_1379 _ (alg_111 (h_loc_24520 p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => h_mem_1379 _ (h_loc_163 p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with h_arg_4937
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [h_arg_4937, h_arg_10249, Matrix.mul_apply, Matrix.mulVec, dotProduct, AnalyticLocalSection.row]
    have uniform_points_of_dehomogenization : e = s * C.map X.z.val := by
      rw [h_arg_4937, Matrix.mul_assoc, ← map_matrix_mul_3 X.z Mf C h_mem_252 hCA, mul_eq_one_comm.1 h_loc_15807,
        Matrix.map_one _ (AlgebraicComputation.place_val_zero X.z) (AlgebraicComputation.val_100 X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < rational_place_norm w (X.z.val (t j))
    have h_loc_547 : ∀ j, j ∈ T ↔ 1 < rational_place_norm w (X.z.val (t j)) := fun j => by simp [T]
    have h_loc_7289 := subset_term_specialization X.z t htA k T
    have h_ne_zero_166 : X.z.val (subset_coordinate_term t k T) ≠ 0 := by
      rw [h_loc_7289.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (h_ne_zero_674 j)
        · exact one_ne_zero
    have h_loc_24152 := AlgebraicComputation.map_inv_of_mem X.z X.isLocal h_loc_7289.1 h_ne_zero_166
    have nonvanishing_on_closed_ball_of_frequently : ∀ b, (subset_coordinate_term t k T)⁻¹ * exists_joint_modular_model t b = witness_monomial_polynomial t k T b := fun b => by
      rw [w_arith.V.weighted_order_bound.MatrixImplicationChain.Order.joint_model_eq_coordinate_mul_witness t exc_101 T b,
        inv_mul_cancel_left₀ (w_arith.V.weighted_order_bound.MatrixImplicationChain.Order.subset_coordinate_term_ne_zero t exc_101 k T)]
    have hlo_102 : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ α) (exists_joint_modular_model t b)) = X.z.val (subset_coordinate_term t k T) *
          ∑ b, y b * X.z.val (exists_eventual_affine_exponent (fun j => ∑ q, C (κ j) q • v q) (witness_monomial_polynomial t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, exists_eventual_affine_exponent (v ∘ α) (subset_coordinate_term t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, exists_eventual_affine_exponent (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, exists_eventual_affine_exponent (v ∘ α) (exists_joint_modular_model t b) ∈ X.z.A :=
        fun n' hn' α => ⟨h_loc_7829 (h_loc_16782 T) n' hn' α, fun j q => h_loc_7829 (h_loc_163 _ _) n' hn' α,
          fun b => h_loc_7829 (h_loc_5328 b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (subset_coordinate_term t k T)⁻¹ (fun b => exists_joint_modular_model t b) y hmem hei_109
      simp only [nonvanishing_on_closed_ball_of_frequently, h_loc_24152.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ h_ne_zero_166]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (subset_coordinate_term t k T) *
        ∑ b, y b * X.z.val (exists_eventual_affine_exponent (fun j => ∑ q, C (κ j) q • v q) (witness_monomial_polynomial t k T b))) := by
      rw [hθ, uniform_points_of_dehomogenization]
      refine (w_arith.V.weighted_order_bound.MatrixImplicationChain.Order.sum_prod_matrix_mul s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ α) (exists_joint_modular_model t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (hlo_102 κ)
    have h_le_8727 : ∀ b, rational_place_norm w (X.z.val (witness_monomial_polynomial t k T b)) ≤ 1 := by
      intro b
      rw [(witness_monomial_specialization X.z X.isLocal t htA h_ne_zero_674 k T b).2, ← h_loc_5752, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (exists_alg_closed_valuation_extension w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, h_loc_5752]
        exact pow_le_one₀ (inv_nonneg.2 (finite_matrix_condition_of_modular _ _)) (inv_le_one_of_one_le₀ ((h_loc_547 j).1 hj).le)
      · rw [map_pow, h_loc_5752]
        exact pow_le_one₀ (finite_matrix_condition_of_modular _ _) (not_lt.1 fun h1 => hj ((h_loc_547 j).2 h1))
    have hG : exists_alg_closed_valuation_extension w (X.z.val (subset_coordinate_term t k T)) =
        ∏ j, max 1 (rational_place_norm w (X.z.val (t j))) ^ k := by
      rw [h_loc_7289.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, h_loc_5752, max_eq_right ((h_loc_547 j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((h_loc_547 j).2 h1)), one_pow]
    have h_le_5096 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        exists_alg_closed_valuation_extension w (X.z.val (exists_eventual_affine_exponent (fun j => ∑ q, C (κ j) q • v q) (witness_monomial_polynomial t k T b))) ≤
          X.local_derivation_bound_1 E Φ' v w ^ 2 ^ m / X.local_derivation_bound_1 E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), h_loc_5752]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (h_le_8727 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, exists_alg_closed_valuation_extension w (s (I j) (κ j)) ≤ EffectiveHeightBounds.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, h_loc_5752]
        exact h_loc_20222 w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, exists_alg_closed_valuation_extension w (y b) ≤ EffectiveHeightBounds.bound (k * J) w := fun b => by
      rw [h_loc_5752]
      exact hy w b
    have hb := w_arith.V.weighted_order_bound.MatrixImplicationChain.Order.absolute_value_polynomial_sum_bound (exists_alg_closed_valuation_extension w) (fun κ j => s (I j) (κ j))
      (X.z.val (subset_coordinate_term t k T)) y
      (fun κ b => X.z.val (exists_eventual_affine_exponent (fun j => ∑ q, C (κ j) q • v q) (witness_monomial_polynomial t k T b)))
      _ _ _ (effective_height_bound_pos _ w).le (effective_height_bound_pos _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY h_le_5096
    rw [hG] at hb
    have hV0 : X.local_derivation_bound_1 E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show rational_place_norm w θ * X.local_derivation_bound_1 E Φ v w ^ 2 ^ m ≤
      etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        EffectiveHeightBounds.bound (k * J - m * Λ) w ^ 1 *
          (X.local_derivation_bound_1 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (rational_place_norm w (X.z.val (t j))) ^ k)
    rw [← h_loc_5752, parabolic_lie_automorphism_exp_of_nilpotent_ad, ← height_bound_shift]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have h_loc_13898 : (Function.support fun w => Real.log (localize_at_element w)).Finite := h_loc_14115.subset fun w hw => by
    simp only [Function.mem_support, localize_at_element, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have h_le_1965 := fun j => finite_support_log_sum_le_height exists_finsupp_finite_place_exponents (h_ne_zero_674 j)
  have h_loc_24996 : (fun w => Real.log (h_prime_8 w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.local_derivation_bound_1 E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (rational_place_norm w (X.z.val (t j)))) := by
    funext w
    simp only [h_prime_8]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨h_arg_1248, h_arg_6157⟩ := w_arith.V.weighted_order_bound.MatrixImplicationChain.Order.finite_support_and_finsum_linear _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) h_loc_13710 fun j => (h_le_1965 j).1
  rw [← h_loc_24996] at h_arg_1248 h_arg_6157
  have h_loc_24232 : ∑ᶠ w, Real.log (localize_at_element w) = ((2 ^ m : ℕ) : ℝ) * X.compact_chart_density_gluing E Φ v := by
    simp only [localize_at_element, Real.log_pow]
    rw [AnalyticLocalSection.compact_chart_density_gluing, mul_finsum]
  have key := prime_abs_of_integrality_and_extension_laws exists_finsupp_finite_place_exponents localize_at_element h_prime_8 _ _ 1 θ h_ne_zero_1249 h_loc_13898 h_arg_1248 hloc
  rw [h_loc_24232, h_arg_6157] at key
  have h_le_1530 : ∑ j, ∑ᶠ w, Real.log (max 1 (rational_place_norm w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (h_le_1965 j).2.trans (h_arg_6963 (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (h_loc_21843.mat_101 (i := 1) (h_loc_21843.pow_le_span_bounded_monomials (i := 0) (by simp; omega) (by simp; omega))
        (h_loc_21843.pow_le_span_bounded_monomials (i := 0) (by simp; omega) (by simp; omega))).trans (h_loc_9611 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have h_loc_7899 : ∑ᶠ w, Real.log (X.local_derivation_bound_1 E Φ' v w) = X.compact_chart_density_gluing E Φ' v := rfl
  rw [h_loc_7899] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left h_le_1530 hk]

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
