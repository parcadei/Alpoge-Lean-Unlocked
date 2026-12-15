import P.FinrankCastMono_M06141
import P.HermitianPairingEqTwiceNormSq_M04901
import P.IsTermGroupedCoefficients_M56307
import P.PolynomialAndValuationBounds_M85002

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def polynomial_witt_lift (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : WittCoordinateLift p ι (Pol_101 K fun _ : Fin d => n) :=
  WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)

def witt_lift_polynomial_family_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : Pol_101 K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (polynomial_witt_lift p n K dep Ξ) R) =
      ev K dep (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval z (Ξ l)) R

def witt_lift_polynomial_relation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : Pol_101 K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weight_filtration_1 p dep K 1 N →
    ev K dep (polynomial_witt_lift p n K dep Ξ) R ∈ weight_filtration_1 p (fun _ : Fin d => n) K 1 (e₀ * N)

def witt_lift_polynomial_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : Pol_101 K dep),
    (∀ l, dep l ≤ n) → R ∈ weight_filtration_submodule dep K (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (polynomial_witt_lift p n K dep Ξ) R ∈ weight_filtration_submodule (fun _ : Fin d => n) K y 1 θ

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace corrected_weight_identity

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_universal_eval_map {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : Pol_101 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : Pol_101 K (fun _ : Fin d => n) →+* K)
        (exists_universal_support_polynomial p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem truncate_eval_congr_1 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end corrected_weight_identity

open corrected_weight_identity in
theorem multivariate_elimination : witt_lift_polynomial_family_condition := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_universal_eval_map]
    exact truncate_eval_congr_1 (fun i => truncate_eval_universal_witt (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring,
      WittVector.iterate_frobenius_coeff, WittCoordinateLift.map,
    WittVector.map_coeff, polynomial_witt_lift, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff, map_pow, hj]

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace SubspaceDegree
open Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}
  {σ : Type}

theorem witt_polynomial_filtration_bound (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : MultivariatePolynomial_2.witt_coefficient_condition Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  have height_bound_prod : ∀ s : Finset σ, MultivariatePolynomial_2.witt_coefficient_condition Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ideal_morphism_transport (by push_cast; ring)
  have hc : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (height_bound_prod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem weight_cast_int {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : Mat_100 dep) :
    Finsupp.weight (fun v => (weighted_monomial_index p n T v : ℤ)) a = (Finsupp.weight (weighted_monomial_index p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end SubspaceDegree

open SubspaceDegree number_field_polynomial_property in
theorem witt_polynomial_relation_condition : witt_lift_polynomial_relation_condition := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_loc_23822 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ).F := MultivariatePolynomial_2.monotone_weight_filtration _
  have h : ev K dep (polynomial_witt_lift p n K dep Ξ) R ∈
      (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_eval_mem_filtration _ hm (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frobenius_coeff_mem_filtration (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)) l
        (witt_polynomial_filtration_bound hm (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) zero_le_one (fun i => ?_) (h_loc_23822 l)) (le_refl j)
      simpa using witt_coeff_universal_support (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_coordinate_weights_eq_weight hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_iff_support_weight_le.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
  rw [weight_cast_int, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, scaled_exponent_weight_eq] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property MvPolynomial MultivariatePolynomial_2

namespace sta_100

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : Mri_100 S} {m : ℕ}
  {σ : Type}

theorem witt_polynomial_filtration_bound {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, witt_coefficient_condition Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    witt_coefficient_condition Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).ideal_morphism_transport (add_zero 0)

theorem witt_coefficient_bound_of_perturbation (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, witt_coefficient_condition Φ 0 m (c i)) (hu : ∀ i, witt_coefficient_condition Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    witt_coefficient_condition Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, witt_coefficient_condition Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).ideal_morphism_transport (add_zero γ)).add
        (((witt_polynomial_filtration_bound hf hc P).mul (hu i)).ideal_morphism_transport (zero_add γ))
end exists_surjective_witt_lift

theorem frobenius_scaling_map {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : WittCoordinateLift p ι S) : WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k (WittCoordinateLift.map f z) =
        WittCoordinateLift.map f (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k z) := by
  funext l
  ext j
  simp only [frobenius_scaling_coeff_1, WittCoordinateLift.map, WittVector.map_coeff, map_pow]

theorem eval_witt_map_1 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (WittCoordinateLift.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end sta_100

open sta_100 in
theorem witt_lift_eval_mem_weight_filtration : witt_lift_polynomial_degree_condition := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := witt_complexity_filtration (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotone_weight_filtration _ hxy hQ
  have hK : ∀ c : K, algebraMap K (Pol_101 K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change trdeg_of_independent_coordinate_polynomials _ K y (algebraMap K _ c) ∈ (weighted_polynomial_filtration_1 K _).F 0
    rw [AlgHom.commutes]
    exact constant_mem_weight_zero_2 _ c
  have hC : ∀ c : K, (C c : Pol_101 K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : WittCoordinateLift p ι (Pol_101 K fun _ : Fin d => n) := WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (WittCoordinateLift.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (WittCoordinateLift.map C y) (Ξ l)) =
      WittCoordinateLift.map (algebraMap K (Pol_101 K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [eval_witt_map_1]
    rfl
  have e : polynomial_witt_lift p n K dep Ξ =
      WittCoordinateLift.map (algebraMap K _) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, frobenius_scaling_sub, e1, frobenius_scaling_map, add_sub_cancel]
    rfl
  have h : ev K dep η (trdeg_of_independent_coordinate_polynomials dep K (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine witt_eval_mem_filtration Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_mem_filtration (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine witt_coefficient_bound_of_perturbation hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [WittCoordinateLift.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := witt_coordinate_difference (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_coordinate_weights_eq_weight hn]
      exact mul_lt_mul_of_pos_right (mem_weight_submodule_iff.1 hR a ha) (by positivity)
  rw [eval_translate_witt, ← e] at h
  refine mem_weight_submodule_iff.2 fun a ha => ?_
  have h1 := mem_weight_filtration_iff_1.1 h a ha
  have h2 : Finsupp.weight (fun v => -(weighted_monomial_index p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (weighted_monomial_index p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_int_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      scaled_exponent_weight_eq] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination

end

section

open MvPolynomial
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 ConstantTuple_1

theorem padic_estimate_of_elimination (h₁ : MultivariateElimination.witt_lift_polynomial_family_condition) (h₂ : MultivariateElimination.witt_lift_polynomial_relation_condition) (h₃ : MultivariateElimination.witt_lift_polynomial_degree_condition)
    {B : ℕ → ℕ → ℕ → ℕ}
    (eq_zero_of_grid_vanishing : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ weight_filtration_submodule _ _ (integer_witt_lift p _ ω) 1 θ) → Q = 0) :
    uniform_ternary_bound B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z
  refine eval_derivative_eq_zero.2 fun I _ => ?_
  have exists_weighted_homogeneous_monic_relation : D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ weight_filtration_1 p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N := mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha).trans (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_weight_submodule_iff.2 fun a ha => by
      have h1 := mem_weight_submodule_iff.1 (monomial_mem_weight_filtration I (hω ω h)) a ha
      have h2 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
          adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
      linarith
  have h0 := eq_zero_of_grid_vanishing d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_loc_23822 exists_weighted_homogeneous_monic_relation)
    fun ω h => h₃ p _ ι dep d n Ξ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

namespace w_arith.AllDegreesForm_1.DifferentialHypotheses

open Ari_102.Pri_101.PolynomialElimination_2 in
theorem uniform_ternary_bound_min_complexity_fueter_polya : uniform_ternary_bound fun d n M =>
    min (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (ConstantTuple_1.fueter_polya_parameter_bound d n M) := by
  refine padic_estimate_of_elimination MultivariateElimination.multivariate_elimination MultivariateElimination.witt_polynomial_relation_condition MultivariateElimination.witt_lift_eval_mem_weight_filtration fun d n M p _ => ?_
  rcases le_total (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (ConstantTuple_1.fueter_polya_parameter_bound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => MultivariatePolynomialCoefficients.eq_zero_of_witt_weight_filtration_tests d n M p hp _ θ Q hθ
      (mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple_1.uniform_weight_filtration_bound d n M p hp _

end w_arith.AllDegreesForm_1.DifferentialHypotheses
