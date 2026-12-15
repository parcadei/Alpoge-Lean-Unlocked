module

public import P.DenseRationalPlaceSystemCondition_M08952
public import P.FiniteRangeScaledSteps_M38890
public import P.PrimeWeightBoundOfUniformEstimate_M61067

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

theorem dist_eq_coordinate_dist {A : DenseRationalPlaceSystem} (h : prime_component_map_sup A) (ℓ : Nat.Primes) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel)
    (hx' : x'.EventualResidueModel) : dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (A.F x)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (A.F x')) = dist (A.F x).exists_maximal_ideal_of_valuation (A.F x').exists_maximal_ideal_of_valuation := by
  have hex : ∀ {a b : A.M.F}, CoordinateFrameHypotheses.place_system_condition_1 A a → CoordinateFrameHypotheses.place_system_condition_1 A b → ∀ c c',
      (A.pl ℓ).disjoint_average_norm_dist_bounds (a.step c ⊔ b.step c') = (A.pl ℓ).disjoint_average_norm_dist_bounds (a.step c) ⊔ (A.pl ℓ).disjoint_average_norm_dist_bounds (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.pointwise_eq] using e
  have ha : CoordinateFrameHypotheses.place_system_condition_1 A (A.F x).exists_maximal_ideal_of_valuation := fun c => CoordinateFrameHypotheses.rational_place_image_condition hx _
  have hb : CoordinateFrameHypotheses.place_system_condition_1 A (A.F x').exists_maximal_ideal_of_valuation := fun c => CoordinateFrameHypotheses.rational_place_image_condition hx' _
  show dist ((A.pl ℓ).filtration_point (A.F x).exists_maximal_ideal_of_valuation) ((A.pl ℓ).filtration_point (A.F x').exists_maximal_ideal_of_valuation) = _
  have exists_eval_growth_lipschitz : ∀ y z : A.M.F, dist ((A.pl ℓ).filtration_point y) ((A.pl ℓ).filtration_point z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).filtration_point_lipschitz.dist_le_mul y z
  refine le_antisymm (exists_eval_growth_lipschitz _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, adjoin_bound_of_polynomial_relation⟩ := CoordinateFrameHypotheses.exists_finite_step_approximation (A.pl ℓ).pairing_singleton_eq_integral ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, pulled_back_operator_condition⟩ := CoordinateFrameHypotheses.exists_finite_step_approximation (A.pl ℓ).pairing_singleton_eq_integral hb (ε := ε / 4) (by positivity)
  have e := CoordinateFrameHypotheses.dist_filtration_point (A.pl ℓ) fa fb (hex pa pb)
  have l1 := exists_eval_growth_lipschitz (A.F x).exists_maximal_ideal_of_valuation a'
  have exists_square_decomposition_of_quartic := exists_eval_growth_lipschitz (A.F x').exists_maximal_ideal_of_valuation b'
  have t1 := dist_triangle4 (A.F x).exists_maximal_ideal_of_valuation a' b' (A.F x').exists_maximal_ideal_of_valuation
  have t2 := dist_triangle4 ((A.pl ℓ).filtration_point a') ((A.pl ℓ).filtration_point (A.F x).exists_maximal_ideal_of_valuation) ((A.pl ℓ).filtration_point (A.F x').exists_maximal_ideal_of_valuation)
    ((A.pl ℓ).filtration_point b')
  have c1 := dist_comm ((A.pl ℓ).filtration_point a') ((A.pl ℓ).filtration_point (A.F x).exists_maximal_ideal_of_valuation)
  have c2 := dist_comm b' (A.F x').exists_maximal_ideal_of_valuation
  linarith

end com_125
