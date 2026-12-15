import P.IntegralFractionOfAdjoin_M73891
import P.ExistsCompatibleRingExtension_M80556
import P.DependentOfQuarticEqOne_M26169

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open ArithmeticCoordinates_1 (hom)
variable {D : IsHypersurfacePresentation} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y₀ : complex_coordinate_condition D.n ℝ}
  {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒞 : complex_coordinate_condition D.n ℝ → Prop}
theorem exists_intermediate_field_with_indep_generators [Fintype κ] (c : ConvexCoordinateChart D β cd) (z : ContainsSpecialLinear_1 Z) {V : complex_coordinate_condition D.n ℝ → κ → ℂ} (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition M w (V · i)) (I₀ : Fin (differential_anticommutes_with_action D + 1) → κ)
    (m₀ : y₀ ∈ D.X) (n₀ : W.exists_auxiliary_polynomial_degree_bound D β (fun x => V x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (differential_anticommutes_with_action D + 1) * (Δ * (w * (differential_anticommutes_with_action D + 1) + 1) ^ differential_anticommutes_with_action D + 1))
    (l : differential_anticommutes_with_action D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M k (f · i)) → LieStructureConstants D f → n ≤ Δ * (k + 1) ^ differential_anticommutes_with_action D)
    (s : ∀ k ≤ w * d₀, ∀ u, D.OrthogonalTripotentDecomposition M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, is_dependent_over_set Z (t * V y i)) :
    ∃ k ≤ Fintype.card κ * (w * d₀), ∃ G, D.OrthogonalTripotentDecomposition M k G ∧ (∃ x ∈ D.X, G x ≠ 0) ∧ ∀ y, 𝒞 y → ∀ J, ∃ a b : ℂ, (is_dependent_over_set (A 7 Z) a ∧ is_dependent_over_set (A 7 Z) b) ∧
      b * W.exists_auxiliary_polynomial_degree_bound D β (fun x => V x ∘ J) y ^ w = a * W.exists_auxiliary_polynomial_degree_bound D β (fun x => V x ∘ I₀) y ^ w ∧ (G y ≠ 0 → b ≠ 0) := by
  classical
  choose! t t0 t1 using fun y h => (v y h).2
  obtain ⟨p, p0, p1⟩ : ∃ p : κ → Option (Fin (differential_anticommutes_with_action D + 1)) → κ, (∀ i, p i none = i) ∧ ∀ i l, p i (some l) = I₀ l :=
    ⟨fun i o => o.elim i I₀, fun _ => rfl, fun _ _ => rfl⟩
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : Fintype.card (Option (Fin (differential_anticommutes_with_action D + 1))) ≤ Z := by simpa using l.1
  have k : ∀ i, ∃ d ≤ d₀, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous d ∧ ZeroFreePolydisc (A 4 Z) Q ∧ (∀ x ∈ D.X, eval (fun o => V x (p i o)) Q = 0) ∧
      ∃ x ∈ D.X, eval (fun o => V x (p i o)) (pderiv none Q) ≠ 0 := fun i => by
    obtain ⟨P, a1, a2, a3⟩ := count_1 (Δ := Δ) (w := w) (fun (x : D.X) o => V x (p i o)) fun j m P a b =>
      dim _ m (fun x k => eval (fun o => V x (p i o)) (P k)) (fun k => homogeneous_eval_weight (fun o => exists_valuation_comparison_family _) (a k)) b
    have e0 : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d₀ ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 :=
      ⟨P, a1, hd ▸ a2, fun x m => a3 ⟨x, m⟩⟩
    have ex : ∃ d, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 := ⟨d₀, e0⟩
    have le := Nat.find_min' ex e0
    obtain ⟨P, a1, a2, a3⟩ := Nat.find_spec ex
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_compatible_ring_extension z prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (le.trans l.2.1) (x := fun (y : {y // 𝒞 y}) o => t y * V y (p i o)) (fun y o => t1 y y.2 _) a2 a1
      fun y => (hom a2 _ _).trans (mul_eq_zero_of_right _ (a3 y (v y y.2).1))
    have normal_level_polynomial_bound := s _ (Nat.mul_le_mul_left w le) _ (homogeneous_eval_weight (u := fun x o => V x (p i o)) (fun o => exists_valuation_comparison_family _) definable_formula_exists_arrays) fun y h =>
      (mul_eq_zero.1 ((hom definable_formula_exists_arrays _ _).symm.trans (definable_exists_finite_coefficient_data ⟨y, h⟩))).resolve_left (pow_ne_zero _ (t0 y h))
    exact ⟨_, le, Q, definable_formula_exists_arrays, eva_104, normal_level_polynomial_bound, minimal_homogeneous_relation c (u := fun x o => V x (p i o)) (fun o => (exists_valuation_comparison_family _).1.1) definable_formula_exists_arrays bracket_quadratic_form_le normal_level_polynomial_bound
      (fun j a T b e => by_contra fun n => Nat.find_min ex a ⟨T, n, b, e⟩) m₀ (by simp only [p1]; exact n₀)⟩
  choose d d1 Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data using k
  have fg := fun i => homogeneous_eval_weight (u := fun x o => V x (p i o)) (fun o => exists_valuation_comparison_family _) ((bracket_quadratic_form_le i).pderiv (i := none))
  obtain ⟨x, x1, deformed_anticommutator⟩ := c.eq_of_power_products_eq _ fun i => (fg i).1.1
  refine ⟨_, Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul_left w ((Nat.sub_le _ 1).trans (d1 i)), _,
    orthogonal_decomposition_mul Finset.univ fun i _ => fg i, ⟨x, x1, Finset.prod_ne_zero_iff.2 fun i _ e => (definable_exists_finite_coefficient_data i).elim fun u h => h.2 (deformed_anticommutator i e u h.1)⟩,
      fun y h J => ?_⟩
  have al : ∀ i o, is_dependent_over_set (A 6 Z) (eval (fun o => t y * V y (p i o)) (pderiv o (Q i))) := fun i o =>
    is_dependent_over_set_mono (dependent_eval (Z := A 5 Z) ((coordinate_row_pairing z).definable_vector_combination 5) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.trans (AdjointGeneratingTriple.le_expanded_bound_of_level_le 5 Z)) (AckermannBounds_1.closed_projective_embedding_mono (zero_free_rename_pderiv (Z := A 4 Z) ((coordinate_row_pairing z).definable_vector_combination 4) (definable_formula_exists_arrays i) o) (scale_add 1 4 Z).le)
      fun o => is_dependent_over_set_mono (t1 y h _) (AdjointGeneratingTriple.le_expanded_bound_of_level_le 5 Z)) (scale_add 1 5 Z).le
  have height_succ_le_pow_two := AdjointGeneratingTriple.le_expanded_bound_of_level_le 6 Z
  refine ⟨_, _, ⟨scale_add 1 6 Z ▸ det_pow_dependent_of_entries (Z := A 6 Z) ((coordinate_row_pairing z).definable_vector_combination 6) (by omega) (l.2.2.trans height_succ_le_pow_two)
    (a := of fun i k => eval (fun o => t y * V y (p (J i) o)) (pderiv (some k) (Q (J i)))) fun i k => al _ _,
      scale_add 1 6 Z ▸ dependence_of_bounded_family (Z := A 6 Z) ((coordinate_row_pairing z).definable_vector_combination 6) (by omega) (l.2.2.trans height_succ_le_pow_two) fun i => al (J i) none⟩, ?_, fun g =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)⟩
  · rw [← mul_pow, ← mul_pow]
    refine congrArg (· ^ w) (determinant_relation_of_linear_system (ρ := fun k => row β (V · (I₀ k)) y) (ρ' := fun i => row β (V · (J i)) y) fun i => ?_)
    have := derivation_comparison_of_transcendence_basis c (u := fun x o => V x (p (J i) o)) (fun o => (exists_valuation_comparison_family _).1.1) (bracket_quadratic_form_le _) (eva_104 _) (v y h).1
    simp only [Fintype.sum_option, p0, p1] at this
    simp only [hom (bracket_quadratic_form_le _).pderiv, mul_smul, ← Finset.smul_sum, ← smul_add, this, smul_zero]
  · rw [zero_sub, hom (bracket_quadratic_form_le _).pderiv]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (t0 y h)) (Finset.prod_ne_zero_iff.1 g _ (Finset.mem_univ _)))
theorem mem_and_valuation_lt_one_of_specialization (z : ContainsSpecialLinear_1 Z) {r' a : ℕ} {η₁ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {η' : complex_coordinate_condition D.n ℝ → Fin r' → ℂ} (p : 0 < a) (l : a ≤ Z ∧ r' ≤ Z)
    (h : complex_coordinate_families_condition D (is_dependent_over_set Z) 1 η' fun y i => η y i ^ a) (h' : complex_coordinate_families_condition D (is_dependent_over_set Z) 1 η' fun y i => η₁ y i ^ a) : ∃ k : ℂ, k ≠ 0 ∧ ∀ y ∈ D.X, EventuallyRingHom Z (η' y) →
      ∃ s : ℂ, s ≠ 0 ∧ (∀ i, is_dependent_over_set (A 3 Z) (s * η y i)) ∧ ∀ i, is_dependent_over_set (A 3 Z) (s * (k * η₁ y i)) := by
  obtain ⟨t, P, t0, e⟩ := h
  obtain ⟨t', P', t1, e'⟩ := h'
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (t / t') p
  refine ⟨k, fun u => div_ne_zero t0 t1 (by rw [← hk, u, zero_pow p.ne']), fun y m ⟨_, σ, s0, s1⟩ => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (σ / t) p
  have al : ∀ (T : MvPolynomial (Fin r') ℂ) (u : ℂ), T.IsHomogeneous 1 → (∀ μ, is_dependent_over_set Z (T.coeff μ)) → u ^ a = σ * eval (η' y) T →
      is_dependent_over_set (A 3 Z) u := fun T u a b e => scale_add 2 1 Z ▸ dependent_of_quartic_eq_one (Z := A 1 Z) ((coordinate_row_pairing z).definable_vector_combination 1) p (l.1.trans (AdjointGeneratingTriple.le_expanded_bound_of_level_le 1 Z)) (dependent_eval z (by simpa using l.2)
        ⟨a.totalDegree_le.trans (le_trans (by decide) z), b⟩ s1) (by rw [hom a, pow_one, e])
  refine ⟨s, fun u => div_ne_zero s0 t0 (by rw [← hs, u, zero_pow p.ne']), fun i => al _ _ (e i).1 (e i).2.1 ?_,
    fun i => al _ _ (e' i).1 (e' i).2.1 ?_⟩
  · rw [mul_pow, hs, show η y i ^ a = _ from (e i).2.2 y m]; field_simp
  · rw [mul_pow, mul_pow, hs, hk, show η₁ y i ^ a = _ from (e' i).2.2 y m]; field_simp
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
