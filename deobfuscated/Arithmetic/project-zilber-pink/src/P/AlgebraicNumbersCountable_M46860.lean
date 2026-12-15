import P.WeightPairingOfTwistedConjugacy_M52665

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Z.PolynomialExpressionBound
open Matrix MvPolynomial Filter Topology finite_scale_index.H
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (ultrafilter_limit_condition)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
theorem algebraic_numbers_countable_3 : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
theorem algebraic_adjoin_embedding_bound {s : Set ℂ} {F : Subfield ℂ} (hs : s ⊆ F) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ s) t) : IsAlgebraic F t := by
  have q : ∀ q : ℚ, algebraMap ℚ ℂ q ∈ F := fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F q
  have le : Algebra.adjoin ℚ s ≤ (F.toIntermediateField q).toSubalgebra := Algebra.adjoin_le hs
  exact h.ringHom_of_comp_eq ((algebraMap (Algebra.adjoin ℚ s) ℂ).codRestrict F fun a => le a.2) (RingHom.id ℂ)
    (fun a b e => Subtype.ext (congrArg (fun x : F => (x : ℂ)) e)) (RingHom.ext fun _ => rfl)

end finite_scale_index.Z.PolynomialExpressionBound
