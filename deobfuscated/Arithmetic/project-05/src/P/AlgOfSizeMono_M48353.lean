module
public import P.TwistedDerivative_M05115
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
open w_arith.V w_arith.V.EffectiveForm_1
open Fintype (card)

namespace absolute_height_condition_1

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, com_102⟩ := hx
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, com_102⟩

theorem sized_family_estimate {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, Alg_102 g E.y (D (E.y i))) (hx : Alg_102 g E.y x) :
    Alg_102 (G (G g)) E.y (D x / x) := by
  obtain ⟨h_arg_5863, -, -, -, -, -, -, h_loc_1631, -⟩ := hL
  have hne_103 : Alg_102 (G g) E.y (D x) := h_loc_1631 E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : Alg_102 (G g) E.y x⁻¹ := (h_arg_5863 E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_arg_5863 E (G g) _ _ hne_103 hinv).2.1

end absolute_height_condition_1

theorem matrix_absolute_value_bound_6 : absolute_height_at_fourth_iterate := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, Alg_102 (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => absolute_height_condition_1.sized_family_estimate hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.le_iterate_of_growth 2 g)
  have dif_105 : Alg_102 (G^[3] g) E.y (der_108 D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨absolute_height_condition_1.alg_111 (hG.weight_lt_of_boundary_bound _).le dif_105, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ dif_105 dif_105).2.2.2.1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
