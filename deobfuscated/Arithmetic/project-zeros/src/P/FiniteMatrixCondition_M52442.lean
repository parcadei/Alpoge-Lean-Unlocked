module

public import P.TranslatedFrame_M79430
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

def translated_frame_mul_1 : Prop := independent_sum_bound fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  TranslatedFrame ξ (1 : Matrix B B (witt_vector_ring _)) ∧ ∀ g h : Matrix B B (witt_vector_ring _), TranslatedFrame ξ g → TranslatedFrame ξ h → TranslatedFrame ξ (g * h)

def translated_frame_of_entrywise_congruence : Prop := independent_sum_bound fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (witt_vector_ring p)), (∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) → TranslatedFrame ξ g → TranslatedFrame ξ h

def translated_frame_transvection_condition : Prop := independent_sum_bound fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → TranslatedFrame ξ (Matrix.transvection a b (c : witt_vector_ring p))

def finite_matrix_condition : Prop := independent_sum_bound fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ), TranslatedFrame ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))))

def residue_independence_of_det_one_frames : Prop := prime_residue_condition_4 → independent_sum_bound fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_ring p)), g.det = 1 → TranslatedFrame ξ g) → residue_independence_condition ξ

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
