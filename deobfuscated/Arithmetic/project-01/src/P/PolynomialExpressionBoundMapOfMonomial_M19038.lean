module
public import P.ExistsCountableCompatibleExtension_M35330
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_53

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

section CommonModulusApproximation_1
variable {σ τ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_int_const {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m h

theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 h

theorem bounded_add_2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_rename_of_le {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem degree_height_aeval_le {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem height_polynomial_bound_mono {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : height_polynomial_bound g p) (h : g ≤ g') :
    height_polynomial_bound g' p :=
  ⟨hp.1.trans h, fun k => effective_form_bound_mono h (hp.2 k)⟩

theorem height_bound_const_of_bounded {g : ℕ} {a : MvPolynomial σ ℤ} (h : Bounded_1 g a) : height_polynomial_bound g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact bounded_zero_1 g

theorem height_bound_x_sub_constant {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    height_polynomial_bound g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using effective_form_bound_mono hg (bounded_neg (degree_coeff_bound_variable (σ := σ) i))
  · simpa using bounded_int_const (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact bounded_zero_1 g

theorem le_pow_of_le_sq (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end CommonModulusApproximation_1

variable {n : ℕ}

theorem bounded_option_coeff_2 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : Bounded_1 g P) : Bounded_1 (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine degree_height_aeval_le hP _ fun i => ?_
  have h1 : Bounded_1 (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := effective_form_bound_mono (by omega) (degree_coeff_bound_variable i)
  have h2 : Bounded_1 (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    mv_polynomial_mul_bounded_add (bounded_int_const _ (by simpa using hc i)) (effective_form_bound_mono hg (degree_coeff_bound_variable 0))
  have h3 := bounded_add_2 h1 h2
  rwa [← two_mul] at h3

theorem polynomial_bound_shift {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : height_polynomial_bound g p) :
    height_polynomial_bound (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact bounded_option_coeff_2 hg c hc (hp.2 k)⟩

theorem shift_dvd_iff (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shift_comp_neg c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, neg_shift_comp_shift c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem eval_move_eq_eval_shift {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [aeval_neg_shift]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem rational_eval_of_projective_valuation {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem algebraic_independent_move (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aeval_neg_shift]
  rw [e]
  exact h.comp (tower_exponent_translation (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def integral_coefficient_family (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem filtered_image_move (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : filtered_piece_le_homogeneous_image (integral_coefficient_family c ℓ) ρ θ u x = move c (filtered_piece_le_homogeneous_image ℓ ρ θ u x) := by
  funext j
  simp only [filtered_piece_le_homogeneous_image, integral_coefficient_family, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def projective_coordinate_polynomials (M : ProjectiveImageCriterion s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.exists_finite_bihomogeneous_relations k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def integral_polynomial_substitution (M : ProjectiveImageCriterion s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def polynomial_expression_bound_map_of_monomials (M : ProjectiveImageCriterion s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def projective_relation_polynomial (M : ProjectiveImageCriterion s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (polynomial_expression_bound_map_of_monomials M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem minor_term_base_value (M : ProjectiveImageCriterion s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.value_1 (M.base j) = filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w) j := by
  have hΔ := rational_eval_of_projective_valuation M.indep M.ne_zero.2.2.1
  rw [ProjectiveImageCriterion.value_1, M.integral_polynomial_condition_79.1 j, mul_div_cancel_left₀ _ hΔ]

theorem eval_shifted_projective_family (M : ProjectiveImageCriterion s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (projective_coordinate_polynomials M c k).eval₂ (aeval (filtered_piece_le_homogeneous_image (integral_coefficient_family c M.ℓ) ρ θ u (derivation_minor_term T w))).toRingHom M.y /
      aeval (filtered_piece_le_homogeneous_image (integral_coefficient_family c M.ℓ) ρ θ u (derivation_minor_term T w)) (shift ℤ c M.Δ)) =
      exists_countable_compatible_extension M.value_1 fun j => map (Int.castRingHom ℚ) (polynomial_expression_bound_map_of_monomials M c j) := by
  have hΔ := rational_eval_of_projective_valuation M.indep M.ne_zero.2.2.1
  funext k
  rw [filtered_image_move, aeval_move_shift c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [extension_cast_add]
    simp only [projective_coordinate_polynomials, Fin.addCases_left]
    rw [eval_shift_move c hc]
    rfl
  | right j =>
    rw [extension_nat_add, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [projective_coordinate_polynomials, Fin.addCases_right, Polynomial.eval₂_C]
    simp [polynomial_expression_bound_map_of_monomials, move, aeval_move_shift c hc, minor_term_base_value, hΔ]

def change (M : ProjectiveImageCriterion s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : ProjectiveImageCriterion s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := integral_coefficient_family c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  exists_finite_bihomogeneous_relations := projective_coordinate_polynomials M c
  eqn := integral_polynomial_substitution M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := projective_relation_polynomial M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, has_independent_restrictions, hrel, h_mem_1283⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (le_pow_of_le_sq s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have h_loc_21985 := bounded_option_coeff_2 hs0 c h2 hΔ
    have coefficient_linear_map_3 : ∀ j, Bounded_1 (s + 2) (polynomial_expression_bound_map_of_monomials M c j) := fun j => by
      rw [polynomial_expression_bound_map_of_monomials, sub_eq_add_neg]
      exact bounded_add_2 (effective_form_bound_mono (by omega) (degree_coeff_bound_variable _))
        (bounded_neg (mv_polynomial_mul_bounded_add (bounded_int_const _ (h2 j)) (degree_coeff_bound_variable _)))
    refine ⟨by omega, height_polynomial_bound_mono (polynomial_bound_shift hs0 c h2 hF) hB, effective_form_bound_mono hB h_loc_21985,
      fun o => height_polynomial_bound_mono (polynomial_bound_shift hs0 c h2 (hnum o)) hB, fun j q => ?_,
      effective_form_bound_mono (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [integral_coefficient_family]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [projective_coordinate_polynomials, integral_polynomial_substitution, Fin.addCases_left]
        exact ⟨height_polynomial_bound_mono (polynomial_bound_shift hs0 c h2 (has_independent_restrictions k).1) hB,
          height_polynomial_bound_mono (polynomial_bound_shift hs0 c h2 (has_independent_restrictions k).2) hB⟩
      | right j =>
        simp only [projective_coordinate_polynomials, integral_polynomial_substitution, Fin.addCases_right]
        exact ⟨height_bound_const_of_bounded (effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add h_loc_21985 (degree_coeff_bound_variable j))),
          height_bound_x_sub_constant (by omega) j⟩
    · simp only [projective_relation_polynomial]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact effective_form_bound_mono (by omega) (bounded_add_2 (effective_form_bound_mono (by omega) (degree_coeff_bound_variable _))
          (bounded_neg (bounded_rename_of_le (coefficient_linear_map_3 _) _)))
      · exact effective_form_bound_mono (by omega) (bounded_rename_of_le (hrel _) _)
    · simp only [projective_relation_polynomial]
      rw [dif_neg (by omega), h_mem_1283 _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (tower_exponent_translation c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [integral_polynomial_substitution, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [integral_polynomial_substitution, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (homogeneous_shift c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (tower_exponent_translation c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := tower_exponent_translation c hc
    refine ⟨by rw [hd]; exact homogeneous_shift c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact homogeneous_shift c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, exists_normalized_moment_derivative, homogeneous_shift c has_deriv_at_linear_mul_difference⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [filtered_image_move]
    exact algebraic_independent_move c hc M.indep
  minimal := fun P => by
    rw [filtered_image_move, eval_move_eq_eval_shift, M.minimal, shift_dvd_iff c hc]
  count_eq_sum_card := fun o => by
    rw [filtered_image_move, eval_shift_move c hc, aeval_move_shift c hc]
    exact M.count_eq_sum_card o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [filtered_image_move, eval_shift_move c hc, aeval_move_shift c hc]
    exact h
  integral_polynomial_condition_79 := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [projective_coordinate_polynomials, Fin.addCases_right, Polynomial.eval₂_C]
      rw [filtered_image_move]
      simp [aeval_move_shift c hc]
    · simp only [projective_coordinate_polynomials, Fin.addCases_left]
      rw [filtered_image_move, eval_shift_move c hc, aeval_move_shift c hc]
      exact M.integral_polynomial_condition_79.2 q
  integral_polynomial_eq := by
    have hΔ := rational_eval_of_projective_valuation M.indep M.ne_zero.2.2.1
    intro k
    rw [filtered_image_move]
    induction k using Fin.addCases with
    | left k =>
      simp only [integral_polynomial_substitution, projective_coordinate_polynomials, Fin.addCases_left]
      rw [eval_shift_move c hc, eval_shift_move c hc, aeval_move_shift c hc]
      exact M.integral_polynomial_eq k
    | right j =>
      simp only [integral_polynomial_substitution, projective_coordinate_polynomials, Fin.addCases_right]
      simp [aeval_move_shift c hc, hΔ]
  relations := by
    rw [eval_shifted_projective_family M c hc]
    refine polynomial_relations_of_ker _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [projective_relation_polynomial, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [projective_relation_polynomial, this, map_rename]
  closed := by
    rw [eval_shifted_projective_family M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (exists_countable_compatible_extension M.value_1 _)))
    rw [adjoin_extension_eq_adjoin]
    exact M.closed
  exists_theta_mem_mul_with_smul_identity := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.exists_theta_mem_mul_with_smul_identity L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [aeval_move_shift c hc]
      exact h1
    · rw [eval_shift_move c hc]
      exact h2
    · rw [eval_shift_move c hc, aeval_move_shift c hc]
      exact h3 o

end Change

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_53

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_53

public theorem valuative_rank_one_bounds_1 : local_bound_of_relation_and_growth.integral_extension_condition_53 := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear⟩ := exists_grid_eval_ne_zero M.homogeneous.1 M.ne_zero.2.2.1
  have exists_weighted_homogeneous_monic_relation : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans exists_weighted_homogeneous_monic_relation
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(homogeneous_shift c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (tower_exponent_translation c hc (h.trans (map_zero _).symm)),
    fourier_coeff_translate M.homogeneous.1]
  exact analytic_polynomial_condition_of_special_linear

end w_arith.AbelianHeights_1.GradedOperatorExpansion
