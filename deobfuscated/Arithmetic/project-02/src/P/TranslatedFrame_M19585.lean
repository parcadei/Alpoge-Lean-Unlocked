import P.StableOfIntegralPairing_M71359
import P.ScaleParametersLe_M41383

namespace NumberFieldPolynomials_6

open NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem relation_of_pderiv_ne_zero [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : Isn_100 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    Isn_100 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, fiber_eval_rename, finsum_over_fiber_eq_base_add_ite, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have h_loc_10252 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => h_loc_10252 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [h_loc_10252])

private theorem dual_tangent_estimate (h : degree_coefficient_bounds e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (min_115 v))
    {T : ℕ} (hd : point_set_condition r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b)) → (∀ i ∉ A, projective_point_field_condition (fun _ => ()) n (G i)) →
      Isn_100 (Subtype.val : A → Z) G z → (con_101 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : con_101 e n ≤ T := (iterate_lift_ge e t _).trans hT
  have hs : n ≤ con_101 e n := iterate_lift_ge e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H ∧
    exists_nearby_value_with_bounded_finset (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_loc_8439⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_nonzero_vanishing_polynomial h0
      (by simpa using mul_108 (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_loc_8439
    obtain ⟨G', h4, h5, s, abv_100⟩ := exists_vanishing_polynomial_regular h1 h2 h3
    refine ih (con_101 e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => projective_point_field_condition_mono_1 (hR b hb) hs) (fun i hi => ?_) (relation_of_pderiv_ne_zero hz h5 abv_100) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact mul_108 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (projective_point_field_condition_mono_1 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact projective_point_field_condition_mono_1 (hG i (by simpa [his] using hi)) hs
  have h_le_1240 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := exists_finset_bounded_polynomials_2 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_le_1240 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, eva_108⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H).image (exists_nearby_value_with_bounded_finset (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (specialization_total_degree_le_1 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, block_polynomial_condition.exists_nearby_value_with_bounded_finset _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_loc_8439⟩ | ⟨v, wed_100, hI⟩ := projective_coordinate_bound_3 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_loc_8439 (eva_108 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (min_115 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (wed_100 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have abv_100 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold con_101; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 abv_100) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_le_1240) h3]

theorem nonsingular_coordinate_bound (h : degree_coefficient_bounds e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (min_115 v))
    (hd : point_set_condition r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  dual_tangent_estimate h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end NumberFieldPolynomials_6

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (matrix_parameter_space (Fin g)))

def period_function_condition_1 (q : ℕ) (F : period_coordinate_space (Fin g) → ℂ) : Prop :=
  period_transformation_law Ω q F ∧ ∀ l ∈ L, stable_of_integral_pairing q (geometric_differential l) F = F

noncomputable def exists_torsion_scalar_translate (r : ℕ) (t : matrix_parameter_space (Fin g)) (a : period_coordinate_space (Fin g)) : ℂ :=
  stable_of_integral_pairing 1 (geometric_differential t) (theta_value_1 Ω) ((r : ℝ) • a)

variable {L}

def TranslatedFrame (u : AddMonoid.End (matrix_parameter_space (Fin g) ⧸ L)) (n : ℕ) (a a' : matrix_parameter_space (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : matrix_parameter_space (Fin g)) = ((n : ℚ)⁻¹ • a' : matrix_parameter_space (Fin g))

def galois_period_compatibility (σ : RingAut ℂ) (u : AddMonoid.End (matrix_parameter_space (Fin g) ⧸ L))
    (F F' : period_coordinate_space (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', TranslatedFrame u n a a' → σ (F (geometric_differential a)) = F' (geometric_differential a')

end

structure ComplexTorusAction (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (matrix_parameter_space (Fin g))
  action : Γ →* AddMonoid.End (matrix_parameter_space (Fin g) ⧸ lattice)
  exi_130 : is_period_matrix Ω
  ne_zero : k ≠ 0
  le : lattice ≤ prime_matrix_lattice _
  exponent : ∀ l ∈ prime_matrix_lattice _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', TranslatedFrame (action σ) n a a' → TranslatedFrame (action σ) n b b' →
    σ.1 (complex_phase (matrix_parameter_pairing a b : ℚ)) = complex_phase (matrix_parameter_pairing a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', period_function_condition_1 Ω lattice (r ^ 2) F ∧
    period_function_condition_1 Ω lattice (r ^ 2) F' ∧
    galois_period_compatibility σ.1 (action σ) F F'

namespace ComplexTorusAction

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)

def nor_100 : Set (matrix_parameter_space (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def valuation_subrings_agree_at (r : ℕ) : Prop := ∀ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F →
  (∀ a : matrix_parameter_space (Fin g), (a : matrix_parameter_space (Fin g) ⧸ X.lattice) ∈ X.nor_100 →
    F (geometric_differential a) = 0) → F = 0

structure LinearPeriodAction (p : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    period_vector X.Ω (geometric_differential (p a)) = N *ᵥ period_vector X.Ω (geometric_differential a)
  adjoint : ∀ a b, matrix_parameter_pairing (p a) b = matrix_parameter_pairing a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  der_100 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end ComplexTorusAction

def fixed_torsion_bound_by_torus_action : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K),
  faltings_bound A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : ComplexTorusAction (8 * faltings_bound A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : faltings_model_data A | IsOfFinAddOrder P ∧ ∀ s : faltings_field_data K,
      s • P = P}.encard ≤ X.nor_100.encard

def torus_action_transfer_to_top : Prop := ∀ g Γ (X : ComplexTorusAction g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : ComplexTorusAction (g * Γ.index) 1 ⊤, X.nor_100.encard ≤ Y.nor_100.encard

def reduction_elimination_condition : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : ComplexTorusAction g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.valuation_subrings_agree_at r → ∃ p, X.LinearPeriodAction p (H t).factorial ∧
    ∀ y ∈ X.nor_100, ∃ a, (H t).factorial • y = (p a : matrix_parameter_space (Fin g))

def number_field_condition_27 : Prop := ∀ g k c Γ (X : ComplexTorusAction g k Γ) p, c ≠ 0 → X.LinearPeriodAction p c →
  ∃ g' < g, ∃ Y : ComplexTorusAction g' (k * k * c) Γ,
    {y ∈ X.nor_100 | ∃ a, y = (p a : matrix_parameter_space (Fin g))}.encard ≤ Y.nor_100.encard

end NumberFieldEmbeddings_1

end
