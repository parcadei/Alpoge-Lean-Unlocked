module
public import P.ModelLiftingPrinciples_M00923
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.EffectiveForm_1

abbrev polynomial_index_data (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev arithmetic_polynomial_family_1 (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace polynomial_index_data
variable {ζ φ : Type}

abbrev signed_pair_index (f : φ × Bool) (s : Bool) : polynomial_index_data ζ φ := .inl (f, s)
abbrev signed_coordinate_index (f : φ × Bool) (s : Bool) (i : ζ) : polynomial_index_data ζ φ := .inr (.inl (f, s, i))
abbrev signed_polynomial_index (f : φ × Bool) : polynomial_index_data ζ φ := .inr (.inr (.inl f))
abbrev signed_polynomial_index_2 (f : φ × Bool) : polynomial_index_data ζ φ := .inr (.inr (.inr (.inl f)))
abbrev polynomial_index_rightmost_zero : polynomial_index_data ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev default_polynomial_index_1 : polynomial_index_data ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev default_polynomial_index : polynomial_index_data ζ φ := .inr (.inr (.inr (.inr 2)))

end polynomial_index_data

namespace arithmetic_polynomial_family_1
variable {ι φ : Type}

abbrev variable_polynomial_family (l : ι) : arithmetic_polynomial_family_1 ι φ := .inl l
abbrev arithmetic_family_of_element (f : φ) : arithmetic_polynomial_family_1 ι φ := .inr (.inl f)
abbrev signed_polynomial_family (f : φ × Bool) (s : Bool) : arithmetic_polynomial_family_1 ι φ := .inr (.inr (.inl (f, s)))
abbrev source_polynomial_family : arithmetic_polynomial_family_1 ι φ := .inr (.inr (.inr 0))
abbrev target_polynomial_family : arithmetic_polynomial_family_1 ι φ := .inr (.inr (.inr 1))

end arithmetic_polynomial_family_1

open polynomial_index_data arithmetic_polynomial_family_1

variable {ι ζ φ : Type} [Fintype φ]

def sum_indexed_auxiliary_polynomial (A : ℕ) : MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (signed_polynomial_index f)) * X (.inl (signed_pair_index f true)) ^ A * X (.inr (arithmetic_family_of_element f.1))

abbrev polynomial_coordinate_space_5 (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def inverse_relation_polynomial (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    polynomial_coordinate_space_5 ζ φ → MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ
  | .inl f => X (.inr (arithmetic_family_of_element f)) * X (.inr (variable_polynomial_family (β f))) - 1
  | .inr (.inl q) => X (.inl (signed_pair_index q.1 q.2)) * X (.inr (signed_polynomial_family q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl default_polynomial_index_1) * X (.inr source_polynomial_family) - 1
  | .inr (.inr (.inl true)) => X (.inr target_polynomial_family) * sum_indexed_auxiliary_polynomial A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (signed_coordinate_index q.1 q.2.1 q.2.2)) -
      X (.inl (signed_pair_index q.1 q.2.1)) * X (.inr (variable_polynomial_family (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl default_polynomial_index_1) * sum_indexed_auxiliary_polynomial A - X (.inl polynomial_index_rightmost_zero) *
      (∑ f : φ × Bool, X (.inl (signed_polynomial_index_2 f)) * X (.inl (signed_pair_index f false)) ^ A *
        X (.inr (arithmetic_family_of_element f.1)) + X (.inl default_polynomial_index) * sum_indexed_auxiliary_polynomial A)

def bounded_arithmetic_polynomials (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ) :=
  rename (fun l => Sum.inr (variable_polynomial_family l)) '' S ∪ Set.range (inverse_relation_polynomial z β A)

theorem ideal_point_span_iff {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    vanishes_on_ideal_1 (Ideal.span T) x ↔ ideal_point_condition T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem extended_system_point_iff {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ → R) :
    ideal_point_condition (bounded_arithmetic_polynomials S z β A) x ↔
      ideal_point_condition S (fun l => x (.inr (variable_polynomial_family l))) ∧ ∀ r, aeval x (inverse_relation_polynomial z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem integral_coordinate_polynomial_relation {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : ideal_point_condition S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (h_le_3767 : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    ideal_point_condition (bounded_arithmetic_polynomials S z β A)
      (Sum.elim (fun l : polynomial_index_data ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have form_nonneg_of_mem : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have first_period_eq : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (extended_system_point_iff _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : polynomial_index_data ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (sum_indexed_auxiliary_polynomial A : MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ) = Θ := by
    simp [sum_indexed_auxiliary_polynomial, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [inverse_relation_polynomial, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [form_nonneg_of_mem]
  · simp [first_period_eq]
  · simp [h_le_3767]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem universal_polynomial_coeff_zero (l : L) :
    (exists_universal_support_polynomial p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : RelationTerm fun _ : L => 2) := by
  simp [exists_universal_support_polynomial]
  rfl

private def integral_model_variable (p : ℕ) (K : Type) [Field K] (l : L) : Pol_101 K fun _ : L => 2 :=
  (exists_universal_support_polynomial p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem eval_witt_coordinate [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p L S)
    (l : L) : ev K _ x (integral_model_variable p K l) = (x l).coeff 0 ^ p := by
  rw [integral_model_variable, map_pow, universal_polynomial_coeff_zero]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem generator_mem_weight_filtration_2 [Fact p.Prime] (ω : L → ℝ) (l : L) :
    integral_model_variable p K l ∈ weight_filtration_1 p (fun _ : L => 2) K ω (ω l) := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have wed_100 : a ∈ (X (⟨(l, 0), two_pos⟩ : RelationTerm fun _ : L => 2) ^ p : Pol_101 K fun _ : L => 2).support := by
    rwa [integral_model_variable, universal_polynomial_coeff_zero] at ha
  rw [support_X_pow] at wed_100
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 wed_100]
  unfold finrank_adjoin_le_card_of_galois_labels
  erw [Finsupp.weight_single]
  simp only [exists_monic_division_degree_bound, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem mem_weight_filtration_1 [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : Pol_101 K fun _ : L => 2} (hQ : Q ∈ weighted_polynomial_subspace p (fun _ : L => 2) K 1 γ) :
    Q ∈ weight_filtration_1 p (fun _ : L => 2) K ω (s * γ) := by
  refine mem_iff_support_weight_le.2 fun a ha => (adjoint_bound_mono h a).trans_eq ?_
  rw [← mem_weighted_polynomial_subspace_iff.1 hQ a ha, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem meb_100 [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : Pol_101 K fun _ : L => 2}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ weight_filtration_1 p (fun _ : L => 2) K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

end degrees

private def signed_polynomial_index_1 (f : φ × Bool) (s : Bool) : Option ζ → polynomial_index_data ζ φ :=
  fun o => o.elim (signed_pair_index f s) (signed_coordinate_index f s)

omit [Fintype φ] in
private theorem signed_polynomial_index_injective (f : φ × Bool) (s : Bool) :
    Function.Injective (signed_polynomial_index_1 (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [signed_polynomial_index_1]

private theorem witt_coeff_zero_ne_zero_of_mul_eq_one {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open PrimeLocalAnalysis (padic_matrix_set_transform) in
theorem weighted_polynomial_growth_bound [Finite ζ] (growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (h_loc_17562 : polynomial_ideal_relation (Ideal.span S) z β k) {k' : ℕ}
    {τ : polynomial_index_data ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (h_mem_2368 : ∀ f, τ (signed_pair_index f true) ≤ s ∧ ∀ i, τ (signed_coordinate_index f true i) ≤ s)
    (h_arg_4594 : ∀ f, τ default_polynomial_index_1 + τ (signed_polynomial_index f) + 2 * k * s ≤ γ) :
    weighted_ideal_condition_1 (Ideal.span (bounded_arithmetic_polynomials S z β (2 * k))) polynomial_index_rightmost_zero k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have relative_integrality_2 : chart_good_locus p (padic_matrix_set_transform p) 2 := (growth_duality_hypotheses_of_size_bounds p (padic_matrix_set_transform p) 2).2.2.2.2
  have h_loc_8750 : polynomial_elimination_condition_8 p (padic_matrix_set_transform p) 2 := (growth_duality_hypotheses_of_size_bounds p (padic_matrix_set_transform p) 2).2.2.2.1
  let exists_approximation_of_norm_lt : WittVector p (padic_matrix_set_transform p) →+* padic_matrix_set_transform p := (frobenius (padic_matrix_set_transform p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, exists_approximation_of_norm_lt a = a.coeff 0 ^ p := fun a => by
    simp [exists_approximation_of_norm_lt, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : WittCoordinateLift p (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (padic_matrix_set_transform p), aeval x (sum_indexed_auxiliary_polynomial (2 * k)) =
      ∑ f : φ × Bool, x (.inl (signed_polynomial_index f)) * x (.inl (signed_pair_index f true)) ^ (2 * k) *
        x (.inr (arithmetic_family_of_element f.1)) := fun x => by
    simp [sum_indexed_auxiliary_polynomial]
  have h_gt_5 : ∀ x : WittCoordinateLift p (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (padic_matrix_set_transform p),
      vanishes_on_ideal_1 (Ideal.span (bounded_arithmetic_polynomials S z β (2 * k))) x →
      vanishes_on_ideal_1 (Ideal.span S) (fun l => x (.inr (variable_polynomial_family l))) ∧
      (∀ f s, x (.inl (signed_pair_index f s)) * x (.inr (signed_polynomial_family f s)) = 1) ∧
      (∀ f, x (.inr (arithmetic_family_of_element f)) * x (.inr (variable_polynomial_family (β f))) = 1) ∧
      (∀ f s i, x (.inl (signed_coordinate_index f s i)) =
        x (.inl (signed_pair_index f s)) * x (.inr (variable_polynomial_family (z f.1 i)))) ∧
      x (.inl default_polynomial_index_1) * x (.inr source_polynomial_family) = 1 ∧
      x (.inr target_polynomial_family) * aeval x (sum_indexed_auxiliary_polynomial (2 * k)) = 1 ∧
      x (.inl default_polynomial_index_1) * aeval x (sum_indexed_auxiliary_polynomial (2 * k)) = x (.inl polynomial_index_rightmost_zero) *
        (∑ f : φ × Bool, x (.inl (signed_polynomial_index_2 f)) * x (.inl (signed_pair_index f false)) ^ (2 * k) *
          x (.inr (arithmetic_family_of_element f.1)) + x (.inl default_polynomial_index) * aeval x (sum_indexed_auxiliary_polynomial (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (extended_system_point_iff x).1 ((ideal_point_span_iff _ x).1 hx)
    refine ⟨(ideal_point_span_iff _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [inverse_relation_polynomial, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [inverse_relation_polynomial, sub_eq_zero] using h (.inl f)
    · simpa [inverse_relation_polynomial, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [inverse_relation_polynomial, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [inverse_relation_polynomial, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [inverse_relation_polynomial, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : WittCoordinateLift p (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (padic_matrix_set_transform p),
      vanishes_on_ideal_1 (Ideal.span (bounded_arithmetic_polynomials S z β (2 * k))) x →
      ∀ f, (x (.inr (variable_polynomial_family (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    witt_coeff_zero_ne_zero_of_mul_eq_one ((mul_comm _ _).trans ((h_gt_5 x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, h_loc_23105, h_ne_zero_1222, h_loc_20263⟩ := h_loc_17562 p hkp _ (h_gt_5 x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' h_loc_12151 h_arg_12744 h_arg_5599 using fun f => relative_integrality_2 k (R f) two_pos (h_loc_23105 f)
  let Q : φ × Bool → Bool → Pol_101 (padic_matrix_set_transform p) fun _ : polynomial_index_data ζ φ => 2 :=
    fun f s => pull p (padic_matrix_set_transform p) 2 (signed_polynomial_index_1 f s) (R' f.1)
  have h_loc_8246 : ∀ x : WittCoordinateLift p (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (padic_matrix_set_transform p),
      vanishes_on_ideal_1 (Ideal.span (bounded_arithmetic_polynomials S z β (2 * k))) x → ∀ f s,
      ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (Q f s) =
        exists_approximation_of_norm_lt (x (.inl (signed_pair_index f s))) ^ (2 * k) * exists_approximation_of_norm_lt (x (.inr (arithmetic_family_of_element f.1))) *
          padic_coordinate_eval p z β R (fun l => x (.inr (variable_polynomial_family l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, h_le_4699, height_bound_prod, -⟩ := h_gt_5 x hx
    have hb := congrArg exists_approximation_of_norm_lt (h_le_4699 f.1)
    rw [map_mul, map_one] at hb
    have h1 := (h_loc_8750 _ (signed_polynomial_index_injective (ζ := ζ) f s)).2.2.1 (padic_matrix_set_transform p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := h_arg_5599 f.1 (padic_matrix_set_transform p) ((fun l => x (.inl l)) ∘ signed_polynomial_index_1 f s)
      (fun i => x (.inr (variable_polynomial_family (z f.1 i)))) (witt_coeff_zero_ne_zero_of_mul_eq_one (hden f s)) (height_bound_prod f s)
    have h_loc_16477 : ∀ c b t e : padic_matrix_set_transform p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (pull p (padic_matrix_set_transform p) 2 (signed_polynomial_index_1 f s) (R' f.1)) = _
    rw [h1, h2, padic_coordinate_eval, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact h_loc_16477 _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (h_gt_5 x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : WittCoordinateLift p (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (padic_matrix_set_transform p),
      vanishes_on_ideal_1 (Ideal.span (bounded_arithmetic_polynomials S z β (2 * k))) x →
      ∀ (c : φ × Bool → polynomial_index_data ζ φ) (s : Bool),
      ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (∑ f, integral_model_variable p (padic_matrix_set_transform p) (c f) * Q f s) =
        (∑ f : φ × Bool, exists_approximation_of_norm_lt (x (.inl (c f))) * exists_approximation_of_norm_lt (x (.inl (signed_pair_index f s))) ^ (2 * k) *
          exists_approximation_of_norm_lt (x (.inr (arithmetic_family_of_element f.1)))) *
          padic_coordinate_eval p z β R (fun l => x (.inr (variable_polynomial_family l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, eval_witt_coordinate, ← hbw, h_loc_8246 x hx f s,
      h_loc_20263 _ (h_gt_5 x hx).1 (hβ x hx) f.1 f₀]
    ring
  have h_loc_3191 : ∀ x : WittCoordinateLift p (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (padic_matrix_set_transform p),
      exists_approximation_of_norm_lt (aeval x (sum_indexed_auxiliary_polynomial (2 * k))) = ∑ f : φ × Bool, exists_approximation_of_norm_lt (x (.inl (signed_polynomial_index f))) *
        exists_approximation_of_norm_lt (x (.inl (signed_pair_index f true))) ^ (2 * k) * exists_approximation_of_norm_lt (x (.inr (arithmetic_family_of_element f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have h_mem_2499 : ∀ f, Q f true ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (h_loc_8750 _ (signed_polynomial_index_injective f true)).1 τ _ _ (mem_weight_filtration_1 (fun o => by
      cases o with
      | none => exact (h_mem_2368 f).1
      | some i => exact (h_mem_2368 f).2 i) (h_loc_12151 f.1))
  have h_le_382 : ∀ f s, Q f s ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (h_loc_8750 _ (signed_polynomial_index_injective f s)).1 1 _ _ (mem_weight_filtration_1 (fun _ => le_rfl) (h_loc_12151 f.1))
  have h_loc_1992 : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have exists_weighted_homogeneous_monic_relation : ∀ f s, integral_model_variable p (padic_matrix_set_transform p) (signed_polynomial_index f) * Q f s ∈
      weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 1 _) (h_le_382 f s)
  refine ⟨integral_model_variable p _ default_polynomial_index_1 * ∑ f, integral_model_variable p _ (signed_polynomial_index f) * Q f true,
    ∑ f, integral_model_variable p _ (signed_polynomial_index_2 f) * Q f false +
      integral_model_variable p _ default_polynomial_index * ∑ f, integral_model_variable p _ (signed_polynomial_index f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => meb_100 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 τ _)
      (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 τ _) (h_mem_2499 f))) ?_
    have := h_arg_4594 f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => meb_100 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 1 _) (exists_weighted_homogeneous_monic_relation f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      meb_100 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 1 _) (h_le_382 f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        meb_100 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 1 _) (exists_weighted_homogeneous_monic_relation f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, orbit_height, hinv, -⟩ := h_gt_5 x₀ hx₀
    have hM := congrArg exists_approximation_of_norm_lt orbit_height
    have hΘ := congrArg exists_approximation_of_norm_lt hinv
    rw [map_mul, map_one] at hM hΘ
    rw [h_loc_3191] at hΘ
    rw [map_mul, eval_witt_coordinate, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (h_ne_zero_1222 f₀))
  · intro x hx
    have hrel := congrArg exists_approximation_of_norm_lt (h_gt_5 x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, h_loc_3191] at hrel
    rw [map_mul, map_add, map_mul, eval_witt_coordinate, eval_witt_coordinate, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination padic_coordinate_eval p z β R (fun l => x (.inr (variable_polynomial_family l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem effective_form_bound_mono (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_of_variable_or_constant : Bounded_1 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem bounded_sub_succ_1 (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (bombieri_lang_height_conjecture_holds_1 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((bombieri_lang_height_conjecture_holds_1 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem bounded_add_2 (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_variable_power_product (a b c : σ) (A : ℕ) :
    Bounded_1 (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable a)
    ((bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (degree_coeff_bound_variable b) A)) (degree_coeff_bound_variable c)
  exact effective_form_bound_mono (by omega) h

private theorem bounded_sum_of_card_le_pow_two {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, Bounded_1 g (f i)) : Bounded_1 (g + Fintype.card τ) (∑ i, f i) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem auxiliary_polynomial_size_bound {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : polynomial_set_condition g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : polynomial_set_condition g' (bounded_arithmetic_polynomials S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : Bounded_1 (A + 2 + c)
      (sum_indexed_auxiliary_polynomial A : MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ) :=
    bounded_sum_of_card_le_pow_two _ fun _ => bounded_variable_power_product _ _ _ A
  have height_bound_prod : ∀ a b : polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ, Bounded_1 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => mv_polynomial_mul_bounded_add (degree_coeff_bound_variable a) (degree_coeff_bound_variable b)
  have hunit : ∀ a b : polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ,
      Bounded_1 g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    effective_form_bound_mono (by omega) (bounded_sub_succ_1 (height_bound_prod a b) (effective_form_bound_mono (by omega) bounded_of_variable_or_constant))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact effective_form_bound_mono hg ((bombieri_lang_height_conjecture_holds_1 ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) hθ)
      (effective_form_bound_mono (by omega) bounded_of_variable_or_constant))
  · exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (effective_form_bound_mono (by omega) (degree_coeff_bound_variable _))
      (height_bound_prod _ _))
  · have hsum : Bounded_1 (A + 2 + c) (∑ f : φ × Bool, X (.inl (signed_polynomial_index_2 f)) *
        X (.inl (signed_pair_index f false)) ^ A * X (.inr (arithmetic_family_of_element f.1)) :
          MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ) :=
      bounded_sum_of_card_le_pow_two _ fun _ => bounded_variable_power_product _ _ _ A
    have h_loc_24055 : Bounded_1 (1 + (A + 2 + c)) (X (.inl default_polynomial_index) * sum_indexed_auxiliary_polynomial A :
        MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ) := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) hθ
    have combine_arithmetic_bounds := bounded_add_2 (effective_form_bound_mono (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) h_loc_24055
    have hU := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (σ := polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) (.inl polynomial_index_rightmost_zero)) combine_arithmetic_bounds
    have hM : Bounded_1 (1 + (A + 2 + c)) (X (.inl default_polynomial_index_1) * sum_indexed_auxiliary_polynomial A :
        MvPolynomial (polynomial_index_data ζ φ ⊕ arithmetic_polynomial_family_1 ι φ) ℤ) := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) hθ
    have h := bounded_sub_succ_1 (effective_form_bound_mono (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [inverse_relation_polynomial]
    exact effective_form_bound_mono (by omega) h

omit [Fintype φ] in
theorem polynomial_index_cardinality [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (polynomial_index_data ζ φ) + Fintype.card (arithmetic_polynomial_family_1 ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end w_arith.scalar_extension_condition_1.EffectiveForm_1
