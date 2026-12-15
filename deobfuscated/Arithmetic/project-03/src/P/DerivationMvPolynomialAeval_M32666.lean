module
public import P.NumberFieldSpecializationCondition_M13085
public import P.EffectiveFormBoundMono_M40612

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
open MvPolynomial w_arith.V.EffectiveForm_1
open scoped Nat

private theorem self_le_of_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem iterate_lower_bound {G : ℕ → ℕ} (hG : Num_100 G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (self_le_of_prime_power_window_2 hG b).trans (iterate_lower_bound hG n (G b))

private theorem variable_derivative_evaluation {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem derivation_mv_polynomial_aeval {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, variable_derivative_evaluation, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem differential_coordinate_system_bound {s : ℕ} {E : FinitelyIndexedField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aev_100 : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : DifferentialCoordinateSystem s E w a₀ T aev_100 x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.derivation_minor_specialises (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← derivation_mv_polynomial_aeval, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem differential_coordinate_system_relation {s : ℕ} {E : FinitelyIndexedField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aev_100 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : DifferentialCoordinateSystem s E w a₀ T aev_100 x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.derivation_minor_specialises (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem differential_coordinate_system_compatibility {s : ℕ} {E : FinitelyIndexedField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aev_100 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : DifferentialCoordinateSystem s E w a₀ T aev_100 x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.derivation_minor_specialises (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.derivation_minor_specialises (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem aeval_vanishing_of_common_root {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (hlo_136 : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (eq_zero_of_rat_mul_integral : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have exists_det_difference_representation : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (eq_zero_of_rat_mul_integral j))
  intro P hP
  obtain ⟨a, ha⟩ := hlo_136 P hP
  have h0 := RingHom.mem_ker.mp (exists_det_difference_representation ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem finite_field_condition_6 : exists_normalized_homogeneous_opposite_maps := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T aev_100 x v E₀ f₀ hS lie_weight_generator hgen hx hD hW
  have h_loc_23042 : Pol_100.rational_matrix_height_condition G := hT.1.1.2.2.2.2.2.2.2.2.1
  have commuting_matrix_polynomial_relation : Specialises_1 w x := by
    have h := specialises_comp Sum.inl hgen.derivation_minor_specialises
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have eva_108 : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (commuting_matrix_polynomial_relation p h)
  obtain ⟨f, hf, hlo_136⟩ := hS.generated
  by_cases eq_zero_of_rat_mul_integral : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := eq_zero_of_rat_mul_integral
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h_loc_23042 E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.pro_100.2.2 l) (effective_form_bound_mono lie_weight_generator (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact iterate_lower_bound hG 8 (G e)
    exact ⟨H, h_ne_zero_173, effective_form_bound_mono hle h_loc_24104, h_loc_9833 F x commuting_matrix_polynomial_relation (hx.1 _ (hf j).1)⟩
  · have hI := aeval_vanishing_of_common_root hlo_136 (w := w) (fun j => not_not.mp fun h => eq_zero_of_rat_mul_integral ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, eva_108 _ hD, eva_108 _ hW, fun t => ⟨fun P hP => differential_coordinate_system_bound hgen t P (hI P hP),
      differential_coordinate_system_relation hgen t, fun t' => differential_coordinate_system_compatibility hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (eva_108 _ hα.ne_zero).isUnit⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
