module
public import P.FieldVectorMatrixCondition_M92795

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift

abbrev sta_100 (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def polynomial_order_bound_1 (r t : ℕ) : ℕ := Fintype.card (sta_100 r t) - 1

theorem card_mixed_embedding_index (r t : ℕ) : Fintype.card (sta_100 r t) = polynomial_order_bound_1 r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (polynomial_order_bound_1 r t + 1) ≃ sta_100 r t :=
  (Fintype.equivFinOfCardEq (card_mixed_embedding_index r t)).symm

def unit_or_inverse {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem unit_or_inverse_none {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : unit_or_inverse u none = 1 := rfl

theorem unit_or_inverse_mul {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    unit_or_inverse (u * s) ε = unit_or_inverse u ε * unit_or_inverse s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [unit_or_inverse, mul_comm]

theorem unit_or_inverse_map {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : unit_or_inverse (fun j => Units.map (f : R →* S) (u j)) ε = f (unit_or_inverse u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [unit_or_inverse]

theorem is_unit_unit_or_inverse {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (unit_or_inverse u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [unit_or_inverse]

variable {T : PolynomialGroupFunctor ρ} {t : ℕ}

structure AffineChartSections (E : AdditiveGroupFunctorLift T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.WittCoordinateLift R
  proj_sec_etale_solution : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.EtaleSolution (E.proj (sec b R x)) b x.1
  map_section : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  coefficient_none_eq_pow : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  etale_solution_spec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.WittCoordinateLift R) x, T.EtaleSolution Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  aeval_chart_transition : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.WittCoordinateLift R) (x x' : Fin (r + 1) → R)
    (hx : T.EtaleSolution Q b x) (hx' : T.EtaleSolution Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.etale_solution_reindex_iff hx⟩ - sec b' R ⟨x', T.etale_solution_reindex_iff hx'⟩ = E.witt_transform_of_linear_independent (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * unit_or_inverse s ε
  etale_solution_zero_coord : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.WittCoordinateLift L) x, T.EtaleSolution Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : AdditiveGroupFunctorLift T t}

def AffineChartSections.exists_embedding_tensor_retraction (D : E.AffineChartSections) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (polynomial_order_bound_1 r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * unit_or_inverse u (index r t c).2.2

end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
