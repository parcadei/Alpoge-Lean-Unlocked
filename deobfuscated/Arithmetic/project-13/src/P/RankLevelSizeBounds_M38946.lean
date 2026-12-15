import P.ModelLiftingPrinciples_M89658

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section MultivariatePolynomialCoefficients

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def matrix_support_condition (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def respects_coordinate_orders (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma property_of_transvection_mul {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (exists_linear_derivation_matrix : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab exists_linear_derivation_matrix) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma of_mul_transvection {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (exists_linear_derivation_matrix : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab exists_linear_derivation_matrix)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma transvection_preserves_matrix_support {s : Finset σ} {g : Matrix σ σ R} (hg : matrix_support_condition s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : matrix_support_condition s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma respects_orders_transvection_mul {o : σ → ℕ} {g : Matrix σ σ R} (hg : respects_coordinate_orders o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : respects_coordinate_orders o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma respects_orders_mul_transvection {o : σ → ℕ} {g : Matrix σ σ R} (hg : respects_coordinate_orders o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : respects_coordinate_orders o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma left_transvection_preserves_determinant {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma det_mul_transvection {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

private lemma matrix_support_induction_map {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (stable_subspace_of_commuting_span : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, matrix_support_condition s g → IsUnit g.det → respects_coordinate_orders o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : matrix_support_condition s g) (hd : IsUnit g.det) (ho : respects_coordinate_orders o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases h_le_515 : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ h_le_515)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have exists_linear_derivation_matrix : o k ≤ o i := stable_subspace_of_commuting_span i hmem
    apply property_of_transvection_mul hT hmul (Ne.symm hik) exists_linear_derivation_matrix 1
    refine H _ (transvection_preserves_matrix_support hg hk _ _)
      (by rw [left_transvection_preserves_determinant (Ne.symm hik)]; exact hd)
      (respects_orders_transvection_mul ho exists_linear_derivation_matrix _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, h_le_515, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ h_le_515)

omit [Field K] in
private lemma matrix_support_induction_unit {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, matrix_support_condition s g → IsUnit g.det → respects_coordinate_orders o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, matrix_support_condition s g → IsUnit g.det → respects_coordinate_orders o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho h_le_515 h0 => H g hg hd ho h_le_515 fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t h_loc_6798 ih =>
    intro g hg hd ho h_le_515 h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho h_le_515 fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have exists_linear_derivation_matrix : o k ≤ o j := ho k j hz.2
    apply of_mul_transvection hT hmul (Ne.symm hz.1) exists_linear_derivation_matrix (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [det_mul_transvection (Ne.symm hz.1)]; exact hd)
      (respects_orders_mul_transvection ho exists_linear_derivation_matrix _) (by rw [hcol _ _ (Ne.symm hz.1), h_le_515]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          add_zero]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, h_le_515, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
private lemma matrix_induction_step {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, matrix_support_condition (s.erase k) g → IsUnit g.det → respects_coordinate_orders o g → Q g)
    (g : Matrix σ σ R) (hg : matrix_support_condition s g) (hd : IsUnit g.det) (ho : respects_coordinate_orders o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with h_arg_11332
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with h_arg_13085
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : matrix_support_condition (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have dif_105 : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have h_loc_23380 : respects_coordinate_orders o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows dif_105 h_loc_23380)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

private theorem ordered_matrix_induction {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : respects_coordinate_orders o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, matrix_support_condition s g → IsUnit g.det → respects_coordinate_orders o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | eva_108
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, stable_subspace_of_commuting_span⟩ := s.exists_min_image o eva_108
    refine matrix_support_induction_map hT hmul φ hφ hk stable_subspace_of_commuting_span (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrix_support_induction_unit hT hmul hk hu (fun g hg hd ho h_le_515 hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact matrix_induction_step hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (h_le_515 ▸ hu) hr

end MultivariatePolynomialCoefficients

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma lifted_basis_mul_unit_det {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (witt_vector_ring p)}
    (hG : IsUnit G.det) {M : Matrix σ B (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) : IntegralDifferentialBasis (G * M) := by
  let φ : witt_vector_ring p →+* padic_matrix_set_transform p := WittVector.constantCoeff
  have hc : ∀ x : witt_vector_ring p, x.coeff 0 = φ x := fun _ => rfl
  have h_loc_83 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have h_linIndep_7 : LinearIndependent (padic_matrix_set_transform p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 h_linIndep_7)
  have h := (Matrix.linearIndependent_rows_of_isUnit h_loc_83).map' _ hinj
  unfold IntegralDifferentialBasis
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

private theorem siegel_interpolation_relation {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}
    (hξ : SumPullbackCompatibility ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → characteristic_locus → ZMod (p ^ n)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (h_loc_9611 : ∀ α γ, o α ≤ o γ → ∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) m ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m)
    (G : Matrix σ σ (witt_vector_ring p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (witt_vector_ring p)) (hM : IntegralDifferentialBasis M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (witt_vector_ring p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (witt_vector_ring p), IntegralDifferentialBasis M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : witt_vector_ring p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc exists_linear_derivation_matrix
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : witt_vector_ring p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.finite_polynomial_system_estimate Z M a b c 0 x hbc int_109 hM fun m => h_loc_9611 b c exists_linear_derivation_matrix m
  have hD : ∀ d : σ → witt_vector_ring p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d int_109 hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (lifted_basis_mul_unit_det hh.1 hM), hh.2 M hM]⟩
  exact (ordered_matrix_induction hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

theorem linear_independence_prime_bound : core_bound_condition := by
  intro h_mem_550 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho dif_105 hg
  have is_unit_of_matrix_base_change : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact dif_105
  have h_le_351 : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have h_loc_9611 : ∀ α γ, o α ≤ o γ → ∀ m,
      norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (α, j)) m ≤ norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (γ, j)) m := by
    intro α γ hαγ m
    rw [(h_mem_550 S o ho).2.2.1 α m, (h_mem_550 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold projective_direction_relation
    rw [is_unit_of_matrix_base_change]
    exact lifted_basis_mul_unit_det hG hw
  · unfold SubobjectIntervalQuotient.field_range_le_of_ratios_generate
    rw [is_unit_of_matrix_base_change]
    exact siegel_interpolation_relation (S.cont P hP).exists_nonsingular_derivative_matrix E hE (relation_of_nonmembership o) o h_loc_9611 _ hG h_le_351 _ hw

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace local_factor_prime_condition
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}
structure RankLevelSizeBounds (L : ArithmeticScaleData A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.ThetaAdditionLaw ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤
      Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  analytic_component_size : 2 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.local_log_height ∧ L.h ≤ L.top ∧
      (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.local_log_height + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * prime_measure_bound L.S.c₀ (K + 2) L.ρ (K + 2) +
        (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * prime_field_constant A.F ≤ L.h ∧
    k * L.top + prime_counting_scale L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.auxiliary_matrix_minor ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  prime_density_constant : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η +
      ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.prime_density_constant ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  polynomial_and_ideal_conditions : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤
      k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧
      r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 /
      (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
theorem deg_101 (h : L.ScaleSeparationBounds) : RankLevelSizeBounds L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, scaled_observable_preserves_invariant_tensors, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩,
      ⟨sz, -, H1, x⟩, ⟨-, dl, auxiliary_matrix_minor, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have dedekind_valuation_condition_1 : (1 : ℝ) ≤ L.U := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ dedekind_valuation_condition_1 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ dedekind_valuation_condition_1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have prime_bound_of_valuation_reduction : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have analytic_compatibility : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (analytic_compatibility.trans (pow_le_pow_right₀ dedekind_valuation_condition_1 hi))
  have exists_add_hom_ne_zero_on_family : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam_fst : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have h_le_8477 : L.x ≤ L.J := le_trans (le_trans (by linarith)
      (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have complex_sequence_estimate : 1 ≤ L.J := by linarith
  have weierstrass_invariants_and_torsion_mem : m * L.ρ ≤ L.S.ThetaAdditionLaw := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_loc_7769 : (m : ℝ) * L.ρ ≤ L.S.ThetaAdditionLaw := by exact_mod_cast weierstrass_invariants_and_torsion_mem
  have exi_138 : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 9 by norm_num)])
        (le_mul_of_one_le_right (by positivity) lam_fst)
  have h_loc_8961 : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have rho_eq_of_mem_level_two : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have maximal_valuation_difference : (1 : ℝ) ≤ L.S.ThetaAdditionLaw := by exact_mod_cast L.S.one_le
  have c0 := L.S.exists_bihomogeneous_coordinates.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ThetaAdditionLaw : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_7769 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ThetaAdditionLaw →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have first_variable_not_mem_ideal : 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3 := by positivity
  have eta_100 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have h_loc_17681 : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have blo_104 : L.J ≤ L.h := by
    rw [ArithmeticScaleData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ dedekind_valuation_condition_1 (show 3 ≤ 30 by norm_num)).trans
        lam).trans
      (le_self_pow₀ lam_fst two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [ArithmeticScaleData.top, ArithmeticScaleData.h]; field_simp
  have local_log_height : L.local_log_height = (L.U : ℝ) ^ 2 * L.h := by rw [ArithmeticScaleData.local_log_height, ArithmeticScaleData.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have adjoint_relation_of_local_coordinates : 0 ≤ L.top := h0.trans hT
  have h_loc_22736 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ complex_sequence_estimate two_ne_zero) (by positivity)) l₃
  have mu_ne_zero : 0 ≤ L.μ₁ := le_trans (by positivity) h_loc_22736
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_loc_23634 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, ArithmeticScaleData.ε]; field_simp
  have h_loc_16774 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_loc_23634, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans
        (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial])
        (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (exists_uniform_valuation_bound_of_is_algebraic hij) t0)
  have h_le_1698 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le dedekind_valuation_condition_1
  refine ⟨⟨by rw [prime_bound_of_valuation_reduction, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast h_loc_8961⟩,
    ⟨hm ▸ weierstrass_invariants_and_torsion_mem, ?_, ex, by linarith, h_le_8477⟩, ?_,
        ⟨h0, local_log_height ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r tendsto_inv_pow_at_top_zero r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left
        (le_abs_self D) L.S.parameter_nonneg_4).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _)
          (by positivity))).trans_eq
      (by rw [ArithmeticScaleData.top]; ring)
    have a₂ : c * L.local_log_height ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (local_log_height ▸ by positivity)).trans_eq (by rw [local_log_height]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, prime_measure_bound]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14)
        (mul_nonneg (by linarith) (eta_100 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) maximal_valuation_difference)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((eta_100 (by linarith)).2.trans (by linarith)) (eta_100 (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (eta_100 (by linarith)).1
        ((eta_100 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 14 by norm_num)]) h_loc_7769 (by positivity)
          (by positivity)))
    have t₃ := w first_variable_not_mem_ideal (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * prime_field_constant A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) rho_eq_of_mem_level_two (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ dedekind_valuation_condition_1 (by norm_num))
            (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans
            (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [ArithmeticScaleData.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, prime_counting_scale, prime_bound_of_valuation_reduction]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) h_loc_17681
    have t := term (i := 60) (eta_100 one').1 ((eta_100 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 60 by norm_num)]) h_loc_7769 (by positivity)
          (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 14 by norm_num), one 6]) adjoint_relation_of_local_coordinates
    linarith
  · rw [prime_bound_of_valuation_reduction]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) auxiliary_matrix_minor
  · exact mul_le_mul_of_nonneg_right (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 32 by norm_num)]) adjoint_relation_of_local_coordinates
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right h_loc_7769
        (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.inv_sq_pos.le)
    have a₂ := mul_le_mul_of_nonneg_right analytic_compatibility (zero_le_one.trans complex_sequence_estimate)
    have a₃ := w (zero_le_one.trans complex_sequence_estimate) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans complex_sequence_estimate) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.prime_density_constant 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w mu_ne_zero (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans dedekind_valuation_condition_1) mu_ne_zero]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.inv_sq_pos.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity))
                (mul_nonneg (by positivity) L.S.parameter_nonneg_4) (by positivity)
        _ = _ := by rw [h_loc_23634]; ring⟩
    rw [eK, prime_bound_of_valuation_reduction, ← hε]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 25 by norm_num),
        mul_nonneg (pow_nonneg (zero_le_one.trans dedekind_valuation_condition_1) 6) ε0.le]
  · rw [← hε]
    have exists_square_decomposition_of_quartic := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendsto_inv_pow_at_top_zero two_ne_zero).1
        (by linarith)
    have h_loc_22315 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans dedekind_valuation_condition_1)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ tendsto_inv_pow_at_top_zero (by positivity) two_ne_zero).1 (by
      have := w exists_square_decomposition_of_quartic (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans dedekind_valuation_condition_1) exists_square_decomposition_of_quartic])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left exists_add_hom_ne_zero_on_family.le dedekind_valuation_condition_1],
      (div_le_div_of_nonneg_left exists_square_decomposition_of_quartic (by norm_num) U).trans (by linarith), ?_⟩
    rw [ArithmeticScaleData.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans h_loc_22315) (zero_le_one.trans complex_sequence_estimate),
      mul_nonneg (mul_nonneg (zero_le_one.trans dedekind_valuation_condition_1) exists_square_decomposition_of_quartic) (zero_le_one.trans complex_sequence_estimate)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_loc_23634]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [h_loc_23634]; field_simp
    rw [q₁, q₃, eK, ← hε, h_loc_23634]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans dedekind_valuation_condition_1) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 25 by norm_num)]
end local_factor_prime_condition

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
