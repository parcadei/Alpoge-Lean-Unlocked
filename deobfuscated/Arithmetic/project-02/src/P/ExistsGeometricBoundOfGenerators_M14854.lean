module
public import P.SequenceBound_M90933
public import P.ExistsChartForParameterFiber_M33429
public import P.AevalSpecialise_M69208

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev marked_index_space (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B := Sum.inl ()

def marked_index_space.exists_geometric_bound_of_generators (l : Fin (r + 1)) : marked_index_space r B := Sum.inr (Sum.inl l)

def marked_index_space.exists_factor_cyclic_quotient (l : Fin (r + 1)) (b : B) : marked_index_space r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def marked_index_space.shift (l : Fin (r + 1)) (b : B) : marked_index_space r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def marked_index_space.exists_etale_principal_quotient (b : B) : marked_index_space r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def reindex_auxiliary_polynomial (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (marked_index_space r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim marked_index_space.exists_aeval_compatible_specialization marked_index_space.exists_geometric_bound_of_generators) q

theorem card_marked_index_space :
    Fintype.card (marked_index_space r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [marked_index_space, Fintype.card_sum, Fintype.card_prod]

theorem card_marked_index_le {G : ℕ → ℕ} (hG : Num_100 G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (marked_index_space r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [card_marked_index_space]
  nlinarith

theorem specialization_marked_coordinates {A : Type} [CommRing A] (v : marked_index_space r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (reindex_auxiliary_polynomial q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v marked_index_space.exists_aeval_compatible_specialization)
      fun l => v (marked_index_space.exists_geometric_bound_of_generators l)) q := by
  rw [reindex_auxiliary_polynomial, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def auxiliary_substitution_1 (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : marked_index_space r B → MvPolynomial (marked_index_space r B) ℤ
  | Sum.inl () => rename (fun _ => marked_index_space.exists_aeval_compatible_specialization) μ
  | Sum.inr (Sum.inl l) => if l = o then X (marked_index_space.exists_geometric_bound_of_generators l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (marked_index_space.exists_factor_cyclic_quotient l b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) - X (marked_index_space.exists_geometric_bound_of_generators l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (marked_index_space.shift l b) - 1 - X (marked_index_space.exists_factor_cyclic_quotient l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (marked_index_space.exists_etale_principal_quotient b) * X (marked_index_space.exists_geometric_bound_of_generators b.1) ^ e - reindex_auxiliary_polynomial qs

def coordinate_fiber (o : Fin (r + 1)) : Finset (marked_index_space r B) :=
  (Finset.univ.erase o).image marked_index_space.exists_geometric_bound_of_generators

def chart_quotient_relations {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    marked_index_space r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def growth_index (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
