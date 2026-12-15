import P.ModelLiftingPrinciples_M89658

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
