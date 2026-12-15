import P.ExplicitInequalities_M86570
import P.FiniteFamilyLeTower_M69786

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.CommonModulusApproximation_1

open Finset NumberFieldEmbeddings_1.Closed_1

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [IterateUpperBound H s x i] [IterateUpperBound H s y j]
  [IterateUpperBound H s z k] [IterateUpperBound H s u l] [IterateUpperBound H s v m] [ArithmeticHypotheses H E] [WeightedLevelRepresentation H C]

instance iterate_upper_bound_sixty_four : IterateUpperBound H s 64 2 := .iterate_bound_of_small_input (by decide)

instance iterate_upper_bound_one_hundred_twenty_eight : IterateUpperBound H s 128 2 := .iterate_bound_of_small_input (by decide)

instance iterate_upper_bound_one_thousand : IterateUpperBound H s 1000 2 := .iterate_bound_of_small_input (by decide)

instance : IterateUpperBound H s (polynomial_law_degree x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold polynomial_law_degree
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (translated_frame_prime_degree_bound E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold translated_frame_prime_degree_bound polynomial_complexity_bound_of_sequence
  have : IterateUpperBound H t (list_size_bound x y z) _ := inferInstance
  have (q) (k : rooted_direction_relation H t q) := IterateUpperBound.value_1 (H := H) (s := t) (x := k.val) (y := separated_basis_degree_bound x y (list_size_bound x y z))
    (C := fun k => NumberFieldPolynomials_6.bound (E k))
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (degree_threshold_2 E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold degree_threshold_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (height_degree_bound E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold height_degree_bound
  exact .hei_100 (.pol_100 (b := fun _ => .pol_100 (b := fun _ => by
    extract_lets N D
    have : IterateUpperBound H t N _ := inferInstance
    have : IterateUpperBound H t D _ := inferInstance
    infer_instance))) (by decide)

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.CommonModulusApproximation_1
