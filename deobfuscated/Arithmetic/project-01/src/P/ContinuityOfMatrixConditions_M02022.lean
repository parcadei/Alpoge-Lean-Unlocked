import P.DisjointAverageNormDistBounds_M20993
import P.SkewPairingOfTendsto_M66240

set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem continuity_of_matrix_conditions : continuous_matrix_condition_1 → matrix_family_continuity_condition → continuous_on_rep_coordinates := by
  intro coordinate_evaluation_condition tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr h_arg_9465 j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.matrix_continuity_2 (F.iso t ht) (fr t ht) h_arg_9465).2.2.2.2.2.2.1 j
  have K := fun t ht => (coordinate_evaluation_condition (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine ValuedPolynomialMaps.continuous_at_gram_of_coordinates O P₀.σ (fun t => compare_local_sections (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, ValuedPolynomialMaps.involution_compression P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact ValuedPolynomialMaps.ske_100 P₀.d P₀.σ F.matrix_continuity_2.1.d_skew_adjoint h1 h2 h3

end ProjectiveVarieties_1.centralizes_rational_vector
