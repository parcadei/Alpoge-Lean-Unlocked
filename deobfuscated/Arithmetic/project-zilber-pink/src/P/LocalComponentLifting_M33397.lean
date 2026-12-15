module

public import P.HomogeneousSystemOfIntegralExtension_M89446
import P.HomogeneousGradientEstimate_M13501

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ}

def PolarizedPeriodData (p : ℕ) (j s : B → ℕ) : Type :=
  {I : PolynomialElimination_2.Mat_100 (relation_term_degree j) // ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (PolarizedPeriodData p j s) := (finite_bounded_valuation_indices p (Fact.out : p.Prime).pos j s).fintype
def witt_period_evaluation {s : B → ℕ} (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (x : PolarizedPeriodData p j s → M.toint_102.W) : M.toint_102.W :=
  ∑ I, PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem monomial_action_formula {V : Type} [AddCommGroup V] [Module (preserves_product_and_polynomial p) V]
    (x : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ V)
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), (x.sum fun I v => PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j)
        ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 :=
  MultivariateSpecialization.valuation_eigenvalue_injective (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem witt_sum_identity {V : Type} [AddCommGroup V] [Module (preserves_product_and_polynomial p) V] (x : PolynomialElimination_2.Mat_100 (relation_term_degree
    j) →₀ V) (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) :
    x J ∈ Submodule.span (preserves_product_and_polynomial p) (Set.range fun ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) =>
      x.sum fun I v => PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial I 1) • v) :=
  MultivariateSpecialization.etale_eval_mem_minimal_prime (p := p) LinearMap.id (fun ξ => Submodule.subset_span
      (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : PolarizedPeriodData p j s → M.toint_102.W) : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.W :=
    ∑ I, Finsupp.single I.1 (x I)
private theorem evaluation_extension_eq {s : B → ℕ} (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (x : PolarizedPeriodData p j s → M.toint_102.W) :
    MultivariateSpecialization.eigenvalue_valuation_eq_of_integral_left_mul ξ (ext x) = witt_period_evaluation ξ x := by
  simp [ext, witt_period_evaluation, MultivariateSpecialization.eval_finsupp_single]
private theorem ext_apply_period_data {s : B → ℕ} (x : PolarizedPeriodData p j s → M.toint_102.W) (I : PolarizedPeriodData p j s) : ext x I.1 = x I :=
    by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I
    (fun b _ hb => Finsupp.single_eq_of_ne fun e => hb (Subtype.ext e.symm)) (by simp)]
  exact Finsupp.single_eq_same
private theorem extension_coeff_eq_zero_of_weight_bound {s : B → ℕ} (x : PolarizedPeriodData p j s → M.toint_102.W)
    {I : PolynomialElimination_2.Mat_100 (relation_term_degree j)}
    (hI : ¬ ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β ≤ s β) : ext x I = 0 := by
  simp only [ext, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg fun (e : b.1 = I) => hI (e ▸ b.2)
theorem eq_zero_of_witt_evaluations_zero {s : B → ℕ} {x : PolarizedPeriodData p j s → M.toint_102.W} (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p),
    witt_period_evaluation ξ x = 0) : x = 0 := by
  funext I
  rw [← ext_apply_period_data x I, monomial_action_formula (ext x) fun ξ => (evaluation_extension_eq ξ x).trans (h ξ)]
  rfl
open Classical in
def SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence (w : SubobjectIntervalQuotient M j c) (s d : B → ℕ) : Matrix (PolarizedPeriodData p j s) (PolarizedPeriodData p j s) M.toint_102.admissible_endomorphisms :=
  Matrix.diagonal fun I => w.G.thi_100 {h | ∀ β, h β * p ^ j β + s β = d β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β}

structure FilteredMatrixExpansion (w : SubobjectIntervalQuotient M j c) (s : B → ℕ) where
  𝕄 : M.Sub (PolarizedPeriodData p j fun β => s β + c * p ^ j β)
  τ : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ Matrix (PolarizedPeriodData p j fun β => s β + c * p ^ j β) (PolarizedPeriodData p j fun β => s
      β + c * p ^ j β) M.toint_102.admissible_endomorphisms
  base : ∀ x, (∀ I, ¬ (∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  trace_span_of_paired_scalars : ∀ J, 𝕄.matrix_image_submodule (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, endomorphism_matrix_action (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p),
    witt_period_evaluation ξ (τ.sum fun J t => PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ε (MvPolynomial.monomial J 1) •
            endomorphism_matrix_action t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) x)
  eventually_filtration_succ_eq : ∀ d, 𝕄.matrix_image_submodule (w.coefficient_bound_of_algebraic_independence _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, endomorphism_matrix_action (τ J) (endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence _ d) x) = endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence _ (d +
      PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p J)) (endomorphism_matrix_action (τ J) x)

section Proof
open MultivariateSpecialization
variable (w : SubobjectIntervalQuotient M j c) {b : B → ℕ}

private theorem diagonal_endomorphism_action {_ : DecidableEq (PolarizedPeriodData p j b)} (f : PolarizedPeriodData p j b → M.toint_102.admissible_endomorphisms)
    (x : PolarizedPeriodData p j b → M.toint_102.W)
    (I : PolarizedPeriodData p j b) : endomorphism_matrix_action (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [endomorphism_matrix_apply, Finset.sum_eq_single I
    (fun i _ hi => by simp [Matrix.diagonal_apply_ne _ hi.symm]) (by simp),
        Matrix.diagonal_apply_eq]
private def exists_ball_eventually_regular (x : PolarizedPeriodData p j b → M.toint_102.W) :
    Matrix (PolarizedPeriodData p j b) (PolarizedPeriodData p j b) M.toint_102.admissible_endomorphisms →ₗ[preserves_product_and_polynomial p] (PolarizedPeriodData p j b → M.toint_102.W) where
  toFun t := endomorphism_matrix_action t x
  map_add' t t' := by
    funext I
    simp [endomorphism_matrix_apply, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [endomorphism_matrix_apply, Finset.smul_sum]

variable (b) in
open Classical in
private def local_component_lifting : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ Matrix (PolarizedPeriodData p j b) (PolarizedPeriodData p j b) M.toint_102.admissible_endomorphisms :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : PolarizedPeriodData p j b => (homogeneous_gradient_estimate w I.1).support)
    (fun J => Matrix.of fun I' I => homogeneous_gradient_estimate w I.1 J I'.1) fun J h => by
      by_contra blo_104
      refine h (Matrix.ext fun I' I => ?_)
      have : homogeneous_gradient_estimate w I.1 J = 0 := by
        by_contra eva_108
        exact blo_104 (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 eva_108⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem local_component_lifting_eq_gradient (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) (I' I : PolarizedPeriodData p j b) : local_component_lifting w b J I' I =
    homogeneous_gradient_estimate w I.1 J I'.1 := rfl

private def hom_200 (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : Module.End (preserves_product_and_polynomial p) (PolarizedPeriodData p j b → M.toint_102.W) :=
    endomorphism_matrix_action (eigenvalue_valuation_eq_of_integral_left_mul ε (local_component_lifting w b))

private theorem monomial_endomorphism_action (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (x : PolarizedPeriodData p j b → M.toint_102.W) : hom_200 w ε x =
    (local_component_lifting w b).sum fun J t => PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ε (MvPolynomial.monomial J 1) •
        endomorphism_matrix_action t x := by
  change exists_ball_eventually_regular x (eigenvalue_valuation_eq_of_integral_left_mul ε (local_component_lifting w b)) = _
  rw [witt_evaluation_eq_finsupp_sum, map_finsuppSum]
  simp only [map_smul]
  rfl

private def endomorphism_evaluation (v : M.toint_102.W) : M.toint_102.admissible_endomorphisms →ₗ[preserves_product_and_polynomial p] M.toint_102.W :=
  LinearMap.applyₗ v ∘ₗ M.toint_102.admissible_endomorphisms.val.toLinearMap

private def relation_height_data (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (y : PolarizedPeriodData p j b → M.toint_102.W) :
    PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.W :=
  ∑ I, Finsupp.mapRange (endomorphism_evaluation (y I)) (map_zero _) (eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I.1))

private theorem homogeneous_sum_apply (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (y : PolarizedPeriodData p j b → M.toint_102.W) (I' :
    PolynomialElimination_2.Mat_100 (relation_term_degree j)) :
    relation_height_data w ε y I' = ∑ I, (eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I.1) I').1 (y I) := by
  simp only [relation_height_data, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapRange_apply]
  rfl

private theorem witt_period_evaluation_relation_height (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (y : PolarizedPeriodData p j b → M.toint_102.W) :
    eigenvalue_valuation_eq_of_integral_left_mul ξ (relation_height_data w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) y) := by
  simp only [relation_height_data, witt_period_evaluation, map_sum, ← map_range_commutes_eigenvalue, gradient_shift_eq, map_smul]
  rfl

private theorem homogeneous_sum_eq_relation_height (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (y : PolarizedPeriodData p j b → M.toint_102.W)
    (I' : PolarizedPeriodData p j b) : hom_200 w ε y I' = relation_height_data w ε y I'.1 := by
  have e : ∀ I, eigenvalue_valuation_eq_of_integral_left_mul ε (local_component_lifting w b) I' I = eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I.1) I'.1 := fun I => by
    change Matrix.entryLinearMap (preserves_product_and_polynomial p) _ I' I (eigenvalue_valuation_eq_of_integral_left_mul ε (local_component_lifting w b)) =
      Finsupp.lapply (R := preserves_product_and_polynomial p) I'.1 (eigenvalue_valuation_eq_of_integral_left_mul ε (homogeneous_gradient_estimate w I.1))
    rw [map_range_commutes_eigenvalue, map_range_commutes_eigenvalue]
    congr 1
    ext
    simp [local_component_lifting_eq_gradient]
  simp only [hom_200, endomorphism_matrix_apply, e, homogeneous_sum_apply]

private theorem homogeneous_sum_eq_of_period_evaluation {ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)} {y z : PolarizedPeriodData p j b → M.toint_102.W}
    (h : ∀ ξ, witt_period_evaluation ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) y)) : hom_200 w ε y = z := by
  have e : relation_height_data w ε y = ext z := valuation_eigenvalue_injective (p := p) fun ξ => by rw [witt_period_evaluation_relation_height, evaluation_extension_eq, h]
  funext I'
  rw [homogeneous_sum_eq_relation_height, e, ext_apply_period_data]

private theorem local_component_zero_action (y : PolarizedPeriodData p j b → M.toint_102.W) : endomorphism_matrix_action (local_component_lifting w b 0) y = y := by
  have := homogeneous_sum_eq_of_period_evaluation w (ε := 0) (y := y) (z := y) fun ξ => by simp
  rwa [hom_200, eval_zero_eq_constant] at this

private theorem witt_period_evaluation_add (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (x y : PolarizedPeriodData p j b → M.toint_102.W) : witt_period_evaluation ξ (x
    + y) = witt_period_evaluation ξ x + witt_period_evaluation ξ y := by
  simp [witt_period_evaluation, smul_add, Finset.sum_add_distrib]
private theorem witt_period_evaluation_smul (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (r : preserves_product_and_polynomial p) (x : PolarizedPeriodData p j b → M.toint_102.W) :
    witt_period_evaluation ξ (r • x) = r • witt_period_evaluation ξ x := by
  rw [witt_period_evaluation, witt_period_evaluation, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

variable (b) in
private def lie_representation_subquotient : Submodule (preserves_product_and_polynomial p) (PolarizedPeriodData p j b → M.toint_102.W) where
  carrier := {y | ∀ ξ ε, witt_period_evaluation ξ (hom_200 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, witt_period_evaluation_add, witt_period_evaluation_add, map_add, hx, hy]
  zero_mem' ξ ε := by simp [witt_period_evaluation]
  smul_mem' r x hx ξ ε := by rw [map_smul, witt_period_evaluation_smul, witt_period_evaluation_smul, map_smul, hx]

private theorem period_evaluation_translation {y : PolarizedPeriodData p j b → M.toint_102.W} (hy : y ∈ lie_representation_subquotient w b)
    (ξ ε ε' : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    witt_period_evaluation ξ (hom_200 w (ε' + ε) y) = ((w.U ξ)⁻¹ * w.U (ξ + ε')).1.1 (witt_period_evaluation (ξ + ε') (hom_200 w ε y)) := by
  rw [hy ξ, hy (ξ + ε'), ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul,
    mul_assoc, mul_inv_cancel_left, add_assoc]

private theorem homogeneous_sum_comp {y : PolarizedPeriodData p j b → M.toint_102.W} (hy : y ∈ lie_representation_subquotient w b)
    (ε ε' : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    hom_200 w ε' (hom_200 w ε y) = hom_200 w (ε' + ε) y :=
  homogeneous_sum_eq_of_period_evaluation w fun ξ => period_evaluation_translation w hy ξ ε ε'

private theorem local_lift_action_mem {N : Submodule (preserves_product_and_polynomial p) (PolarizedPeriodData p j b → M.toint_102.W)} {y : PolarizedPeriodData p j b → M.toint_102.W}
    (h : ∀ ε, hom_200 w ε y ∈ N) (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) : endomorphism_matrix_action (local_component_lifting w b J) y ∈ N :=
  etale_eval_mem_minimal_prime (p := p) (exists_ball_eventually_regular y) h J

private theorem mem_lie_subquotient_of_support_bound {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : PolarizedPeriodData p j b → M.toint_102.W}
    (hy : ∀ I, ¬ (∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β ≤ s β) → y I = 0) : y ∈ lie_representation_subquotient w b := fun ξ ε => by
  have e : ext (hom_200 w ε y) = relation_height_data w ε y := Finsupp.ext fun I' => by
    by_cases hI' : ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I' β ≤ b β
    · exact (ext_apply_period_data _ ⟨I', hI'⟩).trans (homogeneous_sum_eq_relation_height w ε y ⟨I', hI'⟩)
    rw [extension_coeff_eq_zero_of_weight_bound _ hI', homogeneous_sum_apply]
    refine (Finset.sum_eq_zero fun I _ => ?_).symm
    by_cases hs : ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β ≤ s β
    · obtain ⟨β, hβ⟩ := not_forall.1 hI'
      have h0 := valuation_eigenvalue_image_mem (N := ⊥) (Finsupp.lapply (R := preserves_product_and_polynomial p) I') (x := homogeneous_gradient_estimate w I.1) (fun J => by
        rw [Finsupp.lapply_apply, homogeneous_gradient_vanishes w (β := β) (by have := hs β; have := hb β; omega)];
            exact zero_mem _) ε
      rw [← Finsupp.lapply_apply (R := preserves_product_and_polynomial p), (Submodule.mem_bot _).1 h0]
      rfl
    rw [hy I hs, map_zero]
  rw [← evaluation_extension_eq, e, witt_period_evaluation_relation_height]

open Classical in
private theorem local_component_frame_action (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) (d : B → ℕ) (x : PolarizedPeriodData p j b → M.toint_102.W) :
    endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence b d) (endomorphism_matrix_action (local_component_lifting w b J) x) = endomorphism_matrix_action (local_component_lifting w b J) fun I =>
      (w.G.thi_100 {h | ∀ β, h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p J β + b β =
        d β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β}).1 (x I) := by
  funext I'
  rw [SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence, diagonal_endomorphism_action]
  simp only [endomorphism_matrix_apply, map_sum, local_component_lifting_eq_gradient]
  refine Finset.sum_congr rfl fun I _ => (LinearMap.congr_fun (congrArg Subtype.val
    (frame_matrix_intertwine w.G fun h' h eva_108 => forall_congr' fun β => ?_)) (x I)).symm
  have := valuation_approximation_add w eva_108 β
  omega

open Classical in
private def small (M : Fin_101.{0} (preserves_product_and_polynomial p)) (s b : B → ℕ) : M.Sub (PolarizedPeriodData p j b) :=
  Sub.matrix_image_submodule (Matrix.diagonal fun I : PolarizedPeriodData p j b =>
    if ∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β ≤ s β then 1 else 0) ⊤

private theorem mem_iff_zero_outside_weight_bound {s : B → ℕ} {x : PolarizedPeriodData p j b → M.toint_102.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β ≤ s β) → x I = 0 := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun I => ?_⟩⟩
  · rintro ⟨z, -, rfl⟩ I hI
    rw [diagonal_endomorphism_action, if_neg hI]
    rfl
  rw [diagonal_endomorphism_action]
  split_ifs with hI
  · rfl
  exact (h I hI).symm

variable (b) in
private def theta_bound_of_reduced_periods (s : B → ℕ) : M.Sub (PolarizedPeriodData p j b) :=
  (local_component_lifting w b).support.sup fun J => (small M s b).matrix_image_submodule (local_component_lifting w b J)

private theorem local_action_mem_theta_bound {s : B → ℕ} {x : PolarizedPeriodData p j b → M.toint_102.W} (hx : x ∈ (small M s b).1)
    (J : PolynomialElimination_2.Mat_100 (relation_term_degree j)) : endomorphism_matrix_action (local_component_lifting w b J) x ∈ (theta_bound_of_reduced_periods w b s).1 := by
  by_cases blo_104 : J ∈ (local_component_lifting w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).matrix_image_submodule (local_component_lifting w b J)) blo_104 ⟨x, hx, rfl⟩
  rw [Finsupp.notMem_support_iff.1 blo_104]
  convert (theta_bound_of_reduced_periods w b s).1.zero_mem
  funext I
  simp [endomorphism_matrix_apply]

private theorem theta_bound_le_of_action_mem {s : B → ℕ} {N : Submodule (preserves_product_and_polynomial p) (PolarizedPeriodData p j b → M.toint_102.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, endomorphism_matrix_action (local_component_lifting w b J) x ∈ N) : (theta_bound_of_reduced_periods w b s).1 ≤ N :=
  Finset.sup_induction (p := fun A : M.Sub _ => A.1 ≤ N) bot_le (fun _ h₁ _ h₂ => sup_le h₁ h₂)
    fun J _ => by rintro _ ⟨x, hx, rfl⟩; exact h x hx J
end Proof

theorem exists_disjoint_reindexing (w : SubobjectIntervalQuotient M j c) (s : B → ℕ) : Nonempty (FilteredMatrixExpansion w s) := by
  have hf : ∀ {x}, x ∈ (small M s fun β => s β + c * p ^ j β).1 → x ∈ lie_representation_subquotient w _ :=
    fun hx => mem_lie_subquotient_of_support_bound w (fun _ => le_rfl) (mem_iff_zero_outside_weight_bound.1 hx)
  have h_loc_15316 : (theta_bound_of_reduced_periods w _ s).1 ≤ lie_representation_subquotient w _ :=
    theta_bound_le_of_action_mem w fun x hx => local_lift_action_mem w fun ε ξ ε' => by rw [homogeneous_sum_comp w (hf hx), period_evaluation_translation w (hf hx)]
  refine ⟨⟨theta_bound_of_reduced_periods w _ s, local_component_lifting w _, fun x hx => ?_, fun J => ?_, fun x _ => local_component_zero_action w x,
    fun x hx ξ ε => ?_, fun d => ?_, fun x _ J d => ?_⟩⟩
  · have := local_action_mem_theta_bound w (mem_iff_zero_outside_weight_bound.2 hx) 0
    rwa [local_component_zero_action] at this
  · refine Submodule.map_le_iff_le_comap.2 (theta_bound_le_of_action_mem w fun x hx J' => local_lift_action_mem w (fun ε => ?_) J')
    refine Submodule.mem_comap.2 (local_lift_action_mem w (fun ε' => ?_) J)
    rw [homogeneous_sum_comp w (hf hx)]
    exact MultivariateSpecialization.valuation_eigenvalue_image_mem (exists_ball_eventually_regular x) (local_action_mem_theta_bound w hx) _
  · rw [← monomial_endomorphism_action]
    exact h_loc_15316 hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (theta_bound_le_of_action_mem w fun x hx J => ?_)
    rw [Submodule.mem_comap, local_component_frame_action]
    exact local_action_mem_theta_bound w (mem_iff_zero_outside_weight_bound.2 fun I hI => by rw [mem_iff_zero_outside_weight_bound.1 hx I hI, map_zero]) J
  rw [local_component_frame_action]
  refine congrArg (endomorphism_matrix_action (local_component_lifting w _ J)) (funext fun I => ?_)
  rw [SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence, diagonal_endomorphism_action]
  refine congrArg (fun S => (w.G.thi_100 S).1 (x I)) (Set.ext fun h => ?_)
  simp only [Set.mem_setOf_eq, Pi.add_apply]
  exact forall_congr' fun β => by omega

end Ari_102.Pri_101.prime_power_bound_condition
