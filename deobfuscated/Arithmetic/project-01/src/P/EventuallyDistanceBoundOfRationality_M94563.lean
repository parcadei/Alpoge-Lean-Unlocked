import P.WeightedIrreducibilityBounds_M75648

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open LinearApproximation

abbrev polynomial_index_type_3 (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def satisfies_lie_constraints (L : List (Mie_100 I)) (D : ℕ) (f : polynomial_index_type_3 I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (Mie_100 I)) (F : ν → polynomial_index_type_3 I) (L' : List (Mie_100 I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def eventually_distance_bound_of_rationality {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (Mie_100 I)) : List (Mie_100 κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def lie_word_bound_condition (L : List (Mie_100 I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → Mie_100 κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (eventually_distance_bound_of_rationality e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ EquivariantDomainMap H p) → P.card ≤ exists_ring_maps_with_nilpotent_images c S
def admissible_polynomial_index (f : polynomial_index_type_3 I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def coordinate_polynomial_transform (j : I) (f : polynomial_index_type_3 I) : polynomial_index_type_3 I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def polynomial_method_hypothesis_2 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (Mie_100 I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  ProjectiveKobayashiChain b L → lie_word_bound_condition L 4 b
def residue_ring_matrix_condition : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (Mie_100 I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → polynomial_index_type_3 I) (q : ν → ℕ → polynomial_index_type_3 I), 16 ≤ b → lie_word_bound_condition L c b → (∀ f ∈ L, WeightedIrreducibilityBounds f) → Fintype.card ν ≤ b → (∀ a, admissible_polynomial_index (φ a)) →
  (∀ a k, satisfies_lie_constraints L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → lie_word_bound_condition L' (c + 1) b
def intermediate_field_elimination_condition_1 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (Mie_100 I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → Mie_100 I),
  16 ≤ b → 2 ≤ c → lie_word_bound_condition L c b → lie_word_list_condition b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', admissible_polynomial_index fun x => G x a a') → (∀ j a a', satisfies_lie_constraints L b fun x => Ω j x a a') →
  (∀ j x a a', coordinate_polynomial_transform j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → lie_word_bound_condition L' (c + 4) b
def polynomial_method_condition : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (Mie_100 I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → lie_word_list_condition b L →
  lie_word_bound_condition L c b → ∃ K : PolynomialListBounds c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def mv_polynomial_condition_4 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (Mie_100 I)) (D D' : ℕ) (f f' : polynomial_index_type_3 I),
  (∀ z : ℂ, satisfies_lie_constraints L D fun _ => z) ∧ (∀ u ∈ W L ^ D, satisfies_lie_constraints L D fun x => (u x : ℂ)) ∧
  (satisfies_lie_constraints L D f → (D ≤ D' → satisfies_lie_constraints L D' f) ∧ (satisfies_lie_constraints L D f' → satisfies_lie_constraints L D (f + f')) ∧ (satisfies_lie_constraints L D' f' → satisfies_lie_constraints L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → satisfies_lie_constraints L' D f) ∧
    ∀ α, lie_word_list_condition α L → admissible_polynomial_index f ∧ ∀ j, satisfies_lie_constraints L (D + α) (coordinate_polynomial_transform j f)) ∧
  (∀ (ν : Type) (F : ν → polynomial_index_type_3 I) (P : MvPolynomial ν ℂ), (∀ a, satisfies_lie_constraints L D (F a)) → P.totalDegree ≤ D' →
    satisfies_lie_constraints L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → polynomial_index_type_3 I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, satisfies_lie_constraints L' 1 (F a)) ∧
    (lie_word_list_condition D L → (∀ a, admissible_polynomial_index (F a) ∧ ∀ j, satisfies_lie_constraints L' D (coordinate_polynomial_transform j (F a))) → lie_word_list_condition D L')

end PolynomialMatrix_4
