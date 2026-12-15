import P.MemWeightFiltrationMono_M23824

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem eval_teichmuller_smul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : WittCoordinateLift p ι S) (I : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ relation_term_weight_2 p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, MultivariatePolynomial_2.teichmuller_mul_coeff_2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_polynomial_eval_map {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K z P) := by
  have h : IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, WittVector.map_coeff]
    · simp [IntegralPolynomialModel.witt_vector_mv_polynomial_eval]
  exact RingHom.congr_fun h P

private theorem coeff_mul_teichmuller_pow {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * witt_component_operator n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (truncate_mul_eq_teichmuller_pow n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem integral_model_substitution {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)} (hn : 0 < n) (h_loc_16210 : IntegralPolynomialModel.sum_variable_polynomial p K n
        (β := β) den ≠ 0)
    (hA : A ∈ weight_filtration_1 p _ K 1 b) (hV : IntegralPolynomialModel.vanishes_on_witt_graph p K n den num A) :
    ∑ I ∈ bounded_adjoint_spans_1 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((sum_indexed_witt_vector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) *
        ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) →+* S := (φ : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) →+* S)
  set canonical_transform := sum_indexed_witt_vector p K n (β := β) den
  set d₀ := φ (canonical_transform.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => h_loc_16210 ?_
    have h0 : canonical_transform.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change canonical_transform.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ canonical_transform) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : WittCoordinateLift p (α ⊕ β) S := WittCoordinateLift.map ψ (exists_universal_support_polynomial p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ canonical_transform * y l =
      WittVector.map ψ (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : WittCoordinateLift p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (exists_universal_support_polynomial p _ K (.inl a)) := by
    funext a
    simp [η, X, WittCoordinateLift.map]
  have hden : IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ canonical_transform := by
    rw [hxl, witt_polynomial_eval_map]
    rfl
  have h_mem_816 : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, witt_polynomial_eval_map, ← hy l]
      simp [η]
  have h_loc_25038 : ∀ I : Mat_100 fun _ : α ⊕ β => n, φ (ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ relation_term_weight_2 p I * ev K _ η (monomial I 1) := fun I => by
    rw [map_coordinate_eval, ← eval_teichmuller_smul_monomial]
    congr 1
    refine ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [extended_variable_polynomial, WittCoordinateLift.map, η]
    · have key : WittCoordinateLift.map ψ (extended_variable_polynomial p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ canonical_transform * witt_component_operator n (WittVector.map ψ canonical_transform)) := by
        simp only [WittCoordinateLift.map, extended_variable_polynomial, Sum.elim_inr, IntegralPolynomialModel.right_witt_coordinate_lift, map_mul, map_neg,
            map_sub,
          witt_map_commutes_with_transform, ← hy l, X, canonical_transform, sum_indexed_witt_vector]
        ring
      rw [key, coeff_mul_teichmuller_pow i.2, ← map_pow, mul_comm, MultivariatePolynomial_2.teichmuller_mul_coeff_2,
        WittVector.map_coeff, MultivariatePolynomial_2.teichmuller_mul_coeff_2]
      rfl
  have hsupp : (eventually_distance_bound_of_rationality p _ K A).support ⊆ bounded_adjoint_spans_1 p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => mem_weight_ball_iff.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hA) a (mem_support_iff.mpr ha)
    linarith [degree_nonneg_of_effective (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ bounded_adjoint_spans_1 p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := multi_index_weight_le_1 hn (mem_weight_ball_iff.1 hI)
        rw [map_mul, map_mul, map_pow, h_loc_25038 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [eval_elimination_coordinate] using map_coordinate_eval φ (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, exists_eval_sub_eq_sum X η A hsupp]
    _ = 0 := by rw [h_mem_816, mul_zero]

theorem integral_model_sum_condition (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)} (hn
        : 0 < n)
    (h_loc_16210 : IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ≠ 0) (hA : A ∈ weight_filtration_1 p _ K 1 b)
    (hV : IntegralPolynomialModel.vanishes_on_witt_graph p K n den num A) :
    ∑ I ∈ bounded_adjoint_spans_1 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((sum_indexed_witt_vector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) *
        ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact integral_model_substitution (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn h_loc_16210 hA hV

end ExplicitBounds_1.PolynomialDegreeBounds_1
