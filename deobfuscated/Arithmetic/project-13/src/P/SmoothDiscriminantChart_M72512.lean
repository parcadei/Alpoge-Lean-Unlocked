import P.ValuativeRankOneBounds_M81933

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

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def witt_substitution_family (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (witt_vector_mv_polynomial_eval p K x (ρ i))

def SmoothDiscriminantChart (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, bounded_adjoin_representation p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def witt_polynomial_atlas (x : WittCoordinateLift p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) : Pol_101 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def polynomial_elimination_condition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) →
    ∃ g, SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g

def polynomial_specialization_condition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ weight_filtration_1 p _ K 1 k →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) → SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T
      (witt_substitution_family p ρ x) g →
  wit_100 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_degree_condition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : Mat_100 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weight_filtration_1 p _ K 1 k → witt_polynomial_coordinate_condition_1 p m ρ t k Q →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) → witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g → index p m Γ I ≤ T →
  ∑ i, exists_ring_maps_with_nilpotent_images p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I ∈
      witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) * witt_evaluation_submodule p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def polynomial_reduction_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : Mat_100 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ weight_filtration_1 p _ K 1 k →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (witt_substitution_family p ρ x) g →
  (∀ I' : Mat_100 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I' ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : Mat_100 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (witt_polynomial_atlas p m x g Q).coeff I' ∈
      witt_coordinate_span_1 p K (m + 1) k (fun i : ν => witt_vector_mv_polynomial_eval p K x (ρ i)) * witt_evaluation_submodule p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a + 3 * p ^ m ≤ t * p ^ m →
      (map_of_equiv_add_smul p m x v Q).coeff I ∈
    (𝔅 ⊔ witt_coordinate_span_1 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_vector_mv_polynomial_eval p K x (ρ i.1)) fun a => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l a) *
      witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def multivariate_polynomial_condition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S),
  k < t → witt_polynomial_coordinate_condition_1 p m ρ t k Q → IsUnit (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) → Q = 0

def invariant_family_reduction : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_inverse_mod_high_degree → polynomial_elimination_condition_6
def phase_invariance_transfer_1 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_specialization_condition_10
def phase_action_reduction : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_degree_condition_15
def polynomial_chart_condition : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → polynomial_reduction_property

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def witt_lift_of_matrix (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S a

def deform_witt_lift (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (witt_lift_of_matrix p m v) (witt_substitution_family p ρ x l)

def witt_coordinate_matrix_lift_1 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : WittCoordinateLift p (ν × A) S :=
  fun i => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l i.2

def witt_coefficient_span (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (witt_coordinate_matrix_lift_1 p ρ x v A)).toLinearMap
    (weighted_polynomial_submodule_1 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      weight_filtration_1 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def matrix_lift_polynomial_specialization_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν))
  (x : WittCoordinateLift p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weight_filtration_1 p _ K 1 k →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (witt_polynomial_atlas p m x g Q).coeff I' ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_elimination_condition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : Mat_100 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_filtration_1 p _ K 1 k → SmoothDiscriminantChart p m K w d ((θ + k + 1) * p ^ m) (witt_substitution_family p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (map_of_equiv_add_smul p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v)
        (witt_polynomial_atlas p m x g Q)).coeff I

def polynomial_extension_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : Mat_100 fun _ : σ ⊕ ν => m + 1) (I : Mat_100 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a + U ∧ U ≤ ∑ a ∈ A, exists_ring_maps_with_nilpotent_images p I a),
        witt_coefficient_span p m ρ x v A U * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def witt_atlas_coeff_mem_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → matrix_lift_polynomial_specialization_condition
def phase_polynomial_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_elimination_condition_9
def witt_span_bound_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_extension_condition_2
def polynomial_reduction_of_extension : Prop :=
  SeparatingFormFamily.polynomial_elimination_condition_70 → matrix_lift_polynomial_specialization_condition → polynomial_elimination_condition_9 → polynomial_extension_condition_2 →
    polynomial_reduction_property

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def witt_power_term {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def deform_witt_coordinates (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    WittCoordinateLift p ι (Pol_101 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    witt_power_term p ((δ : WittVector p _) * WittVector.map C u₁ *
      exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l))

def witt_lift_polynomial {K : Type} [Field K] [Algebra K S] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : Pol_101 S fun _ : Option ι => m + 1 :=
  ev K _ (deform_witt_coordinates p m x u₁ e δ n) Q

def witt_matrix_lift {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x u' t : WittCoordinateLift p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ weight_filtration_1 p _ K 1 k ∧
    polynomial_exponent_bound p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ witt_expression_bound p m K w c u ∧
    (∀ l, witt_expression_bound p m K w c (x l)) ∧ ∀ i, bounded_adjoin_representation p K (m + 1) w c (y i)
end Defs

def witt_matrix_entry_filtration_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ)
      (x u' t : WittCoordinateLift p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (Mat_100 fun _ : Option ι => m + 1) → (Mat_100 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (map_of_equiv_add_smul p m x v Q).coeff I =
      ∑ J ∈ (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ witt_evaluation_submodule p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      witt_evaluation_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def polynomial_weight_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ)
      (x u' t : WittCoordinateLift p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → wit_100 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (witt_lift_polynomial p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def polynomial_degree_condition_93 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ)
      (x u' t : WittCoordinateLift p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (witt_lift_polynomial p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * witt_evaluation_submodule p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def polynomial_fiber_condition_1 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition →
    witt_matrix_entry_filtration_bounds
def witt_term_polynomial_degree_condition : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_weight_condition_4
def polynomial_growth_condition_16 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_degree_condition_93

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def augmented_witt_matrix_1 [DecidableEq ι] (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def witt_coordinate_lift_with_extra_var (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    WittCoordinateLift p (Option ι) (Pol_101 S fun _ : Option ι => m + 1) :=
  let Y := exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * witt_power_term p
      h (-e l) n - 1
end Defs

def polynomial_family_condition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x : WittCoordinateLift p ι S)
      (u₁ : WittVector p S)
  (I : Mat_100 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (map_of_equiv_add_smul p m x (augmented_witt_matrix_1 p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (witt_lift_polynomial p m Q x u₁ e δ n).support,
      (witt_lift_polynomial p m Q x u₁ e δ n).coeff J *
          (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ n) (monomial J 1)).coeff I

def polynomial_family_bound_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def polynomial_system_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : Mat_100 fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (witt_coordinate_lift_with_extra_var p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def witt_polynomial_condition_10 : Prop := CharacteristicPhaseAction → polynomial_family_condition_5
def pol_107 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_family_bound_1
def polynomial_atlas_condition_1 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_family_bound_1 → polynomial_system_condition
def endpoint_estimate_condition : Prop :=
  SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_family_condition_5 → polynomial_system_condition → witt_matrix_entry_filtration_bounds

end w_arith.FixedDegree_1

end
