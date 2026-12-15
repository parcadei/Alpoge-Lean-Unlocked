import P.ExistsUniversalSupportPolynomial_M44696
import P.MapUniversalWittPolynomial_M47639

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialRelations_6
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section FiltrationBreakpoints
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def filtered_piece (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem mem_weighted_polynomials_iff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : Pol_101 S fun _ : μ => m + 1} :
    f ∈ ring_filtration_of_submodules p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : RelationTerm fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem multiplicative_ring_filtration (p m : ℕ) (L : ℤ) :
    MultiplicativeAlgebraFiltration (ring_filtration_of_submodules (μ := μ) p m (filtered_piece (K := K) (S := S) L)) := by
  refine multiplicative_filtration_of_submodules (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold filtered_piece
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [filtered_piece]
  · unfold filtered_piece
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem constant_mem_filtration {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : Pol_101 S fun _ : μ => m + 1) ∈ ring_filtration_of_submodules p m (filtered_piece (K := K) L) n := by
  classical
  rw [mem_weighted_polynomials_iff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [filtered_piece, hn]
  · exact zero_mem _

theorem variable_mem_weight_filtration_of_add_eq_zero {p m : ℕ} {L n : ℤ} (v : RelationTerm fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : Pol_101 S fun _ : μ => m + 1) ∈ ring_filtration_of_submodules p m (filtered_piece (K := K) L) n := by
  classical
  rw [mem_weighted_polynomials_iff]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [filtered_piece, Finsupp.weight_single, hn]
  · exact zero_mem _
end FiltrationBreakpoints

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def restricted_relation_term_weight (A : Finset κ) (L : ℤ) (v : RelationTerm fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem relation_weight_estimate (A : Finset κ) (L : ℤ) (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (restricted_relation_term_weight (p := p) A L) I = L * ∑ a ∈ A, (exists_ring_maps_with_nilpotent_images p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, exists_ring_maps_with_nilpotent_images, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [restricted_relation_term_weight, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem witt_graded_fraction_generators {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* finite_polynomial_family m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine constant_mem_filtration ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem graded_generators_of_substitution (hSub : CharacteristicPhaseAction) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0
      (lift_witt_coordinates_1 ρ x v A l) := by
  have hΦ := multiplicative_ring_filtration (K := K) (S := S) (μ := ν × A) p m L
  have h_loc_12216 : ∀ {a b : WittVector p (finite_polynomial_family m S ν κ A)},
      GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0 a →
      GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0 b →
      GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := GradedFractionGenerators.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
      (restricted_relation_term_weight (p := p) A L) 0 (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)) b) :=
    witt_graded_fraction_generators _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
      (restricted_relation_term_weight (p := p) A L) 0 (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s) :=
    witt_graded_fraction_generators _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
      (restricted_relation_term_weight (p := p) A L) 0 (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) :=
    fun a => GradedFractionGenerators.exists_universal_support_polynomial hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [restricted_relation_term_weight]
      split_ifs <;> nlinarith
  have hfr : ∀ l, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
      (restricted_relation_term_weight (p := p) A L) 0 (witt_row_polynomial (m := m) v A l) := fun l =>
    GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => h_loc_12216 (hS _) (hu a)
  have exi_115 : ∀ z : σ ⊕ ν → WittVector p (finite_polynomial_family m S ν κ A),
      (∀ l, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L)) (restricted_relation_term_weight (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A))) z F) :=
    fun z hz F => GradedFractionGenerators.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
      (restricted_relation_term_weight (p := p) A L) 0 (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
        (restricted_relation_term_weight (p := p) A L) (-L)
        (WittVector.map C (witt_subset_coordinate (m := m) ρ x v A (i, a))) := fun a =>
      GradedFractionGenerators.witt_constant_map_identity _ fun j hj => by
        simp only [witt_subset_coordinate, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine variable_mem_weight_filtration_of_add_eq_zero _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have h_le_5357 : ∀ a : A, GradedFractionGenerators p m (ring_filtration_of_submodules (μ := ν × A) p m (filtered_piece (K := K) L))
        (restricted_relation_term_weight (p := p) A L) L
        (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := fun a =>
      GradedFractionGenerators.exists_universal_support_polynomial hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [restricted_relation_term_weight, if_pos a.2]
        nlinarith
    show GradedFractionGenerators _ _ _ _ _ (_ + _ + _)
    refine (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.add hSub hΦ ?_ ?_).1 ?_).1
    · exact GradedFractionGenerators.fg_adjoin_and_is_transcendence_basis hSub hΦ (GradedFractionGenerators.fg_adjoin_and_is_transcendence_basis hSub hΦ (exi_115 _ (fun l => (GradedFractionGenerators.add hSub hΦ (hx l) (hfr l)).1) _)
        (exi_115 _ hx _)) (GradedFractionGenerators.pol_100 hSub hΦ _ _ fun l _ => h_loc_12216 (exi_115 _ hx _) (hfr l))
    · exact GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ =>
        h_loc_12216 (GradedFractionGenerators.pol_100 hSub hΦ _ _ fun l _ => h_loc_12216 (exi_115 _ hx _) (hS _)) (hu a)
    · refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => ?_
      have := GradedFractionGenerators.mul hSub hΦ (hT a) (h_le_5357 a)
      rwa [neg_add_cancel] at this

theorem phase_action_substitution (hSub : CharacteristicPhaseAction)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1)
    (I : Mat_100 fun _ : κ => m + 1) (d : Mat_100 fun _ : ν × A => m + 1)
    (h : ((ev (Pol_101 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (lift_witt_coordinates_1 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, exists_ring_maps_with_nilpotent_images p I a := by
  set E : ℤ := Finsupp.weight (fun w : RelationTerm fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have h_loc_1940 : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hle_121 : Finsupp.weight (fun w : RelationTerm fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := multiplicative_ring_filtration (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := GradedFractionGenerators.graded_witt_substitution_bound hSub hΦ (fun _ => (0 : ℤ)) (lift_witt_coordinates_1 ρ x v A)
    (graded_generators_of_substitution hSub ρ x v A (by linarith)) I' I
  rw [mem_weighted_polynomials_iff] at hmem
  have hd := hmem d
  rw [hle_121, relation_weight_estimate] at hd
  unfold filtered_piece at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (exists_ring_maps_with_nilpotent_images p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (exists_ring_maps_with_nilpotent_images p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (exists_ring_maps_with_nilpotent_images p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end w_arith.FixedDegree_1.PolynomialRelations_6
