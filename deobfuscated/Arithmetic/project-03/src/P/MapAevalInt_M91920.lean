module
public import P.Positivity_M36938
public import P.ThetaPartialAtZero_M23187
public import P.ThetaValueEqZeroShift_M24649

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.composite_growth_bound

open MvPolynomial w_arith.AbelianHeights_1 w_arith.AnalyticHypotheses Matrix Complex

variable {g M : ℕ}

theorem map_aeval_int_3 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_weighted_homogeneous_smul_1 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem holomorphic_subalgebra_ext {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : holomorphic_subalgebra U}
    (h : ∀ x, holomorphic_subalgebra.value_1 x F = holomorphic_subalgebra.value_1 x G) : F = G :=
  Subtype.ext (funext h)

def period_rank_coefficient (R : Der_100 g M → rank_condition_space g M → rank_condition_space g M → Der_100 g M →
    MvPolynomial (Option (Der_100 g M)) ℤ) (a : Der_100 g M) (e e' : rank_condition_space g M)
    (c : Der_100 g M) : period_scalar_algebra g :=
  aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (period_scalar_algebra g) (residue_character_component M)) (period_term 0 M))
    (R a e e' c)

theorem period_relation_vanishes {s : ℕ} {R : Der_100 g M → rank_condition_space g M → rank_condition_space g M →
    Der_100 g M → MvPolynomial (Option (Der_100 g M)) ℤ} (hR : iterated_rank_relation s R)
    (a : Der_100 g M) (e e' : rank_condition_space g M) :
    ∑ c, period_rank_coefficient R a e e' c * period_term 0 M c = 0 ∧
      ∀ j k, (2 : period_scalar_algebra g) ^ g * period_term 0 M a ^ 2 *
        (period_term {j} M e.1 * period_term {k} M e'.1 + period_term {k} M e.1 * period_term {j} M e'.1) =
          ∑ c, period_rank_coefficient R a e e' c * period_term {j, k} M c := by
  let h_loc_5563 : Der_100 g M → polynomial_index_space_1 g := fun c =>
    aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) (polynomial_index_of_multiset 0 M))
      (R a e e' c)
  have hρ : ∀ c, period_rank_coefficient R a e e' c = period_algebra_map g (h_loc_5563 c) := by
    intro c
    rw [period_rank_coefficient, show period_algebra_map g (h_loc_5563 c) = (period_algebra_map g).toRingHom (h_loc_5563 c) from rfl]
    dsimp only [h_loc_5563]
    erw [map_aeval_int_3]
    congr 2
    funext o
    cases o with
    | none => exact ((period_algebra_map g).commutes _).symm
    | some b => rfl
  have com_102 : ∀ (x : complex_coordinate_domain g) c, holomorphic_subalgebra.value_1 x (h_loc_5563 c) =
      aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) (theta_value_at_level M (matrix_of_coordinates x.1)))
        (R a e e' c) := by
    intro x c
    rw [show holomorphic_subalgebra.value_1 x (h_loc_5563 c) = (holomorphic_subalgebra.value_1 x).toRingHom (h_loc_5563 c) from rfl]
    dsimp only [h_loc_5563]
    erw [map_aeval_int_3]
    congr 2
    funext o
    cases o with
    | none => exact (holomorphic_subalgebra.value_1 x).commutes _
    | some b =>
      show theta_partial_derivative 0 M (matrix_of_coordinates x.1) 0 b = theta_value_at_level M (matrix_of_coordinates x.1) b
      rw [theta_value_at_level, theta_value_eq_zero_shift]
  have h_loc_13536 : ∀ (x : complex_coordinate_domain g) (s' : Multiset (Fin g)) (b : Der_100 g M),
      holomorphic_subalgebra.value_1 x (polynomial_index_of_multiset s' M b) = theta_partial_derivative s' M (matrix_of_coordinates x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, h_loc_5563 c * polynomial_index_of_multiset 0 M c = 0 := by
      refine holomorphic_subalgebra_ext fun x => ?_
      simp only [map_sum, map_mul, map_zero, com_102, h_loc_13536]
      have h := (H _ x.2).1
      simp only [theta_value_at_level, theta_value_eq_zero_shift] at h ⊢
      exact h
    have := congrArg (period_algebra_map g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : polynomial_index_space_1 g) ^ g * polynomial_index_of_multiset 0 M a ^ 2 *
        (polynomial_index_of_multiset {j} M e.1 * polynomial_index_of_multiset {k} M e'.1 + polynomial_index_of_multiset {k} M e.1 * polynomial_index_of_multiset {j} M e'.1) =
          ∑ c, h_loc_5563 c * polynomial_index_of_multiset {j, k} M c := by
      refine holomorphic_subalgebra_ext fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, com_102, h_loc_13536]
      have h := (H _ x.2).2 j k
      simp only [theta_value_at_level, theta_value_eq_zero_shift, period_polynomial_coordinate] at h ⊢
      exact h
    have := congrArg (period_algebra_map g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem theta_square_relation_identity {s : ℕ} {R : Der_100 g M → rank_condition_space g M →
    rank_condition_space g M → Der_100 g M → MvPolynomial (Option (Der_100 g M)) ℤ}
    (hR : iterated_rank_relation s R) (a : Der_100 g M) (e e' : rank_condition_space g M) :
    ((2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M a) ^ 2) • (distinguished_period_scalar g • period_grid_scalar M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (period_scalar_algebra g) (residue_character_component M))
        fun b => period_algebra_map g (theta_constant M b)) (R a e e' c) • grid_period_scalar M c := by
  obtain ⟨H0, H2⟩ := period_relation_vanishes hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (period_scalar_algebra g) (residue_character_component M))
      fun b => period_algebra_map g (theta_constant M b)) (R a e e' c) = distinguished_period_scalar g ^ 3 * period_rank_coefficient R a e e' c := by
    intro c
    rw [period_rank_coefficient, ← aeval_weighted_homogeneous_smul_1 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [period_theta_constant]
  simp only [hhom]
  simp only [period_theta_constant]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [period_grid_scalar, Option.elim_none, mul_zero, period_coordinate_none]
    have h' : ∑ c, distinguished_period_scalar g ^ 3 * period_rank_coefficient R a e e' c * period_term 0 M c = 0 := by
      rw [← mul_zero (distinguished_period_scalar g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [period_grid_scalar, Option.elim_some, period_coordinate_some]
    have := congrArg (distinguished_period_scalar g ^ 4 * period_scalar g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion.composite_growth_bound
