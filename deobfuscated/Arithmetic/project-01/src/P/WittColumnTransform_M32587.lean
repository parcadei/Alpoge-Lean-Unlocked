import P.CharacteristicPhaseAction_M55994

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def coefficient_submodule {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def universal_witt_matrix (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (Pol_101 S fun _ : ι × κ => m + 1)) :=
  fun l k => exists_universal_support_polynomial p (fun _ : ι × κ => m + 1) S (l, k)

def witt_column_transform {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (Pol_101 R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + exists_universal_support_polynomial p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def witt_support_weight_bounds : Prop := witt_coordinate_polynomial_condition → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S) (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ weight_filtration_1 p _ K 1 d → wit_100 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (map_of_equiv_add_smul p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (Pol_101 S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            exists_universal_support_polynomial p _ _ l) G =
        (map_of_equiv_add_smul p m (WittCoordinateLift.map C (WittCoordinateLift.map C x)) (witt_column_transform p m a k (universal_witt_matrix p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ coefficient_submodule 𝔅 →
        2 * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → finrank_adjoin_le_card_of_galois_labels p 1 γ + finrank_adjoin_le_card_of_galois_labels p 1 b ≤ d

def support_weight_lower_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : Mat_100 fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → analytic_coordinate_bound p m B T Q →
  (T + 1) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k →
    ∀ c ∈ ((map_of_equiv_add_smul p m (WittCoordinateLift.map C x) (witt_column_transform p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) c

def is_homogeneous_relation : Prop := polynomial_vanishing_hypothesis → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : Pol_101 K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (Pol_101 K fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def coeff_mem_of_weight_threshold : Prop := is_homogeneous_relation → polynomial_vanishing_hypothesis → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : Pol_101 A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (Pol_101 A fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def witt_column_eval_mem_product : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, bounded_adjoin_representation p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ coefficient_submodule 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → finrank_adjoin_le_card_of_galois_labels p 1 γ + finrank_adjoin_le_card_of_galois_labels p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * witt_evaluation_submodule p K (m + 1) w (c * d : ℕ)

end w_arith.FixedDegree_1
