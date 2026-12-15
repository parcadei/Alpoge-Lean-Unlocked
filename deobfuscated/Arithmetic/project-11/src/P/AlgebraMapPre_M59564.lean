import P.ConstantMemFiltration_M67569
import P.ValuationReductionOfIdealTuple_M11606

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 NumberFieldPolynomials_7.number_field_absolute_bound
  NumberFieldPolynomials_7.number_field_absolute_bound.polynomial_degree_condition_3
open NumberFieldPolynomials_7.FiltrationBreakpoints.MultivariatePolynomials

section analytic_image_condition_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem jacobian_det_map_constant_coeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (valuation_reduction_of_ideal_tuple p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem prime_local_pole_data_pos {m : ℕ} (v : Fin s × Fin m) : 0 < IntegralPolynomialModel.prime_local_pole_data p v := by
  unfold IntegralPolynomialModel.prime_local_pole_data
  have := (Fact.out : p.Prime).pos
  positivity

private theorem total_degree_reduction_le {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (valuation_reduction_of_ideal_tuple p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((number_field_absolute_bound.polynomial_degree_condition_3.total_degree_pderiv_le_of_le_succ l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebra_map_pre_1 {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem pre_zero_of_injective {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebra_map_pre_1 ⟨0, map_zero _⟩, map_zero])

end analytic_image_condition_3

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_polynomial_degree_estimate {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (valuation_reduction_of_ideal_tuple p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    witt_polynomial_approximants (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (ring_filtration_of_submodules (graded_piece (FractionRing (MvPolynomial (Fin (t + 1)) K))) (IntegralPolynomialModel.prime_local_pole_data p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      witt_polynomial_approximants (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (ring_filtration_of_submodules (parameter_filtration (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuation_reduction_of_ideal_tuple p f).det)
          (IntegralPolynomialModel.prime_local_pole_data p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      witt_polynomial_approximants (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (ring_filtration_of_submodules (MultivariatePolynomials.witt_coefficient_filtration (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuation_reduction_of_ideal_tuple p
            f).det hΔ)
          (IntegralPolynomialModel.prime_local_pole_data p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuation_reduction_of_ideal_tuple p f).det with h_loc_24320
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have has_matrix_derivative_at_ratio : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (IntegralPolynomialModel.polynomial_coordinate_ring F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (IntegralPolynomialModel.polynomial_coordinate_ring F (t + 1) m)).injective p
  set S := IntegralPolynomialModel.polynomial_coordinate_ring F (t + 1) m with hS
  have h_mem_621 : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have h_loc_25190 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (graded_piece F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((valuation_reduction_of_ideal_tuple p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using total_degree_adjugate_le (valuation_reduction_of_ideal_tuple p f) (total_degree_reduction_le f hf) i l
  have hinv : ∀ k i l, witt_jacobian_entry p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((valuation_reduction_of_ideal_tuple p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [witt_jacobian_entry, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ has_matrix_derivative_at_ratio, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), integral_coordinate_polynomial (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [integral_coordinate_polynomial, hk, dite_true]
  have h_mem_1226 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_loc_17982 : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (parameter_filtration (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have h_loc_7580 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (MultivariatePolynomials.witt_coefficient_filtration (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have h_loc_5254 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have h_loc_10654 : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨witt_polynomial_degree_estimate_1 (F := F) p f g hf m _ (weighted_filtration_monotone_1 (monotone_graded_piece F) _ _)
    (fun r => by rw [h_mem_621]; exact constant_mem_filtration _ _ (h_loc_25190 _ le_rfl)) 0 1 0 0
    (fun l => constant_mem_filtration _ _ (h_loc_25190 _ le_rfl))
    (fun k i l => constant_mem_filtration _ _ (h_loc_25190 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert variable_mem_weight_filtration_of_add_eq_zero (graded_piece F) (IntegralPolynomialModel.prime_local_pole_data p) 1 (l, ⟨k, hk⟩) using 2
      simp [IntegralPolynomialModel.prime_local_pole_data])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine witt_polynomial_degree_estimate_1 (F := F) p f g hf m _ (weighted_filtration_monotone_1 (monotone_degree_bound Δ) _ _)
      (fun r => by
        rw [h_mem_621]
        exact constant_mem_filtration _ _ (h_loc_17982 _ (algebraMap K R r) le_rfl (by simp [h_loc_5254])))
      0 2 1 1
      (fun l => constant_mem_filtration _ _ (h_loc_17982 _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => constant_mem_filtration _ _ (by
        rw [h_loc_10654]
        exact h_loc_17982 _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine weighted_filtration_monotone_1 (monotone_degree_bound Δ) _ _ ?_
          (variable_mem_weight_filtration_of_add_eq_zero (parameter_filtration (L := F) Δ) (IntegralPolynomialModel.prime_local_pole_data p) 0 _)
        have := h_mem_1226 k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine witt_polynomial_degree_estimate_1 (F := F) p f g hf m _ (weighted_filtration_monotone_1 (polynomial_filtration_monotone_2 Δ hΔ) _ _)
      (fun r => by
        rw [h_mem_621]
        exact constant_mem_filtration _ _ (h_loc_7580 _ 0 (algebraMap K R r) (by simp [h_loc_5254])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => constant_mem_filtration _ _ (h_loc_7580 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => constant_mem_filtration _ _ (h_loc_7580 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((valuation_reduction_of_ideal_tuple p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((valuation_reduction_of_ideal_tuple p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [h_mem_1226 k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine weighted_filtration_monotone_1 (polynomial_filtration_monotone_2 Δ hΔ) _ _ ?_
          (variable_mem_weight_filtration_of_add_eq_zero (MultivariatePolynomials.witt_coefficient_filtration (L := F) Δ hΔ) (IntegralPolynomialModel.prime_local_pole_data p) 0 _)
        have := h_mem_1226 k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section h_arg_12680

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem graded_vanishing_of_jacobian_condition {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (valuation_reduction_of_ideal_tuple p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuation_reduction_of_ideal_tuple p f).det ^ (2 *
          IntegralPolynomialModel.prime_local_pole_data p v)) *
        witt_polynomial_approximants (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : WittCoordinateLift p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (valuation_reduction_of_ideal_tuple p f).det ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuation_reduction_of_ideal_tuple p f).det with h_loc_24320
  obtain ⟨hι, hgen⟩ := jacobian_truncated_lift p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let self_adjoint_projection_unit : Fin (t + 1) × Fin m → U := fun v' =>
    (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (universal_witt_vectors p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have h_loc_7626 : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ self_adjoint_projection_unit (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun transcendence_basis_specialization_step : Fin (t + 1) × ℕ => (x transcendence_basis_specialization_step.1).coeff transcendence_basis_specialization_step.2
  have h_loc_18362 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have h_loc_3755 : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun transcendence_basis_specialization_step : Fin (t + 1) × ℕ => (x transcendence_basis_specialization_step.1).coeff transcendence_basis_specialization_step.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, h_loc_18362, aeval_X]
  have h_loc_18787 : ∀ v', ψ (self_adjoint_projection_unit v') = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have is_unit_of_matrix_base_change := map_witt_polynomial_eval_1 p ψ (universal_witt_vectors p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (universal_witt_vectors p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact h_loc_18362 l n
    rw [hx] at is_unit_of_matrix_base_change
    rw [← is_unit_of_matrix_base_change, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun transcendence_basis_specialization_step : Fin (t + 1) × ℕ => (x transcendence_basis_specialization_step.1).coeff transcendence_basis_specialization_step.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← h_loc_18362, ← map_pow, ← map_mul, h_loc_7626, ← AlgHom.coe_toRingHom, eval₂_comp_left, h_loc_3755]
  congr 1
  funext v'
  exact h_loc_18787 v'

end h_arg_12680

theorem multivariate_poly_property : period_index_condition := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h_loc_24525 : ∀ (A : Type) [CommRing A] [Algebra K A] (x : WittCoordinateLift p (Fin (t + 1)) A),
      (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (valuation_reduction_of_ideal_tuple p f).det := by
    intro A _ _ x
    rw [witt_eval_coeff_zero, jacobian_det_map_constant_coeff]
  by_cases hΔ : (valuation_reduction_of_ideal_tuple p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [h_loc_24525, hΔ, map_zero, zero_pow (by have := prime_local_pole_data_pos (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (valuation_reduction_of_ideal_tuple p f).det with h_loc_24320
  set d : F := algebraMap R F Δ with hd
  have h_mem_1226 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := total_degree_det_le_card_mul_2 (valuation_reduction_of_ideal_tuple p f) (fun _ => g) (total_degree_reduction_le f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have h_loc_14994 : ∀ v : Fin (t + 1) × Fin m,
      ((IntegralPolynomialModel.prime_local_pole_data p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [IntegralPolynomialModel.prime_local_pole_data]
  let ξ : Fin (t + 1) × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring F (t + 1) m :=
      fun v => witt_polynomial_approximants (F := F) p f m v.2 v.1
  let coordinate_values : Fin (t + 1) × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring F (t + 1) m :=
      fun v => C (d ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have h_le_7404 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' h_le_7404, pow_add, Nat.add_sub_cancel' h_le_7404]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (coordinate_values v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (witt_polynomial_degree_estimate f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * IntegralPolynomialModel.prime_local_pole_data p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := h_mem_1226 v.2
      have hw := h_loc_14994 v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R (t + 1) m := fun v =>
    ∑ b ∈ (coordinate_values v).support, monomial b (pre ((coordinate_values v).coeff b))
  have h_cont_70 : ∀ v b, (η v).coeff b = pre ((coordinate_values v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, pre_zero_of_injective hinj]
  have h_loc_204 : ∀ v, map (algebraMap R F) (η v) = coordinate_values v := fun v => by
    ext b
    rw [coeff_map, h_cont_70, algebra_map_pre_1 (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, h_cont_70] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, pre_zero_of_injective hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((witt_polynomial_degree_estimate f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [h_loc_14994] at h1
    push_cast at h1 ⊢
    linarith
  · rw [h_cont_70]
    have hr := (witt_polynomial_degree_estimate f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v) = algebraMap R F (pre ((coordinate_values v).coeff
        b)) := by
      rw [algebra_map_pre_1 (hexists v b)]
      change _ = (C (d ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases filtration_bound_of_clear_denominators Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((coordinate_values v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * IntegralPolynomialModel.prime_local_pole_data p v : ℕ) : ℤ) := by
        have hw := h_loc_14994 v
        have hq := h_mem_1226 v.2
        have prime_measure_eq_3 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * IntegralPolynomialModel.prime_local_pole_data p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          IntegralPolynomialModel.prime_local_pole_data p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [h_loc_24525]
    exact graded_vanishing_of_jacobian_condition f m hΔ η h_loc_204 A x v

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
