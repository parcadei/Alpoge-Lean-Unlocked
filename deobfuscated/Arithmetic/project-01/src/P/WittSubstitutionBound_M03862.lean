import P.ExistsUniversalSupportPolynomial_M44696
import P.MapUniversalWittPolynomial_M47639

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialRelations_6
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

private def graded_piece_1 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section h_arg_6785
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem submodule_filtration_multiplicative (p m : ℕ) (μ : Type) :
    MultiplicativeAlgebraFiltration (ring_filtration_of_submodules (μ := μ) p m (graded_piece_1 K S)) := by
  apply multiplicative_filtration_of_submodules
  · intro U a b hab
    unfold graded_piece_1
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [graded_piece_1]
  · intro a b U U'
    unfold graded_piece_1
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem polynomial_mem_submodule_filtration {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : Pol_101 S fun _ : μ => m + 1) : f ∈ ring_filtration_of_submodules p m (graded_piece_1 K S) n := by
  refine fun d => ?_
  unfold graded_piece_1
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem nonneg_weight_of_coeff_ne_zero {p m : ℕ} {μ : Type} {n : ℤ} {f : Pol_101 S fun _ : μ => m + 1}
    (hf : f ∈ ring_filtration_of_submodules p m (graded_piece_1 K S) n) {d : Mat_100 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : RelationTerm fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold graded_piece_1 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem generator_mem_submodule_filtration {p m : ℕ} {μ : Type} (w : RelationTerm fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : Pol_101 S fun _ : μ => m + 1) ∈ ring_filtration_of_submodules p m (graded_piece_1 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold graded_piece_1
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end h_arg_6785

private theorem relation_term_weight_bound_1 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : RelationTerm fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a : ℕ) : ℤ) := by
  simp only [index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem sum_relation_term_weight_bound {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : RelationTerm fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem witt_substitution_bound [DecidableEq σ] [DecidableEq ν] (hSub : CharacteristicPhaseAction) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1)
    (I : Mat_100 fun _ : κ => m + 1) (d : Mat_100 fun _ : ν × A => m + 1)
    (h : ((ev (Pol_101 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (lift_witt_coordinates_1 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a +
      Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (Pol_101 S fun _ : ν × A => m + 1) := ring_filtration_of_submodules p m (graded_piece_1 K S)
  have hΦ : MultiplicativeAlgebraFiltration Φ := submodule_filtration_multiplicative p m (ν × A)
  let ω : (RelationTerm fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (Pol_101 S fun _ : ν × A => m + 1),
      GradedFractionGenerators p m Φ ω 0 (WittVector.map (C : _ →+* finite_polynomial_family m S ν κ A) s) := fun s =>
    GradedFractionGenerators.witt_constant_map_identity s fun j _ => polynomial_mem_submodule_filtration (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, GradedFractionGenerators p m Φ ω 0 (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (Pol_101 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, GradedFractionGenerators p m Φ ω 0 (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (Pol_101 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_mem_848 : ∀ a ∈ A, GradedFractionGenerators p m Φ ω Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine GradedFractionGenerators.exists_universal_support_polynomial hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_loc_15520 : ∀ a ∉ A, GradedFractionGenerators p m Φ ω (Γ + 1) (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine GradedFractionGenerators.exists_universal_support_polynomial hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_loc_14801 : ∀ a, GradedFractionGenerators p m Φ ω Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_mem_848 a ha
    · exact GradedFractionGenerators.mono hΦ (by omega) (h_loc_15520 a ha)
  have h_loc_19247 : ∀ l, GradedFractionGenerators p m Φ ω Γ (witt_row_polynomial v A l) := by
    intro l
    refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => ?_
    exact GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ (hS (v l a)) (h_loc_14801 a))
  have hx : ∀ l, GradedFractionGenerators p m Φ ω 0 (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) := fun l => hS _
  have h_loc_17045 : ∀ q, GradedFractionGenerators p m Φ ω 1 (WittVector.map (C : _ →+* finite_polynomial_family m S ν κ A)
      (witt_subset_coordinate (m := m) ρ x v A q)) := by
    intro q
    refine GradedFractionGenerators.witt_constant_map_identity _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [witt_subset_coordinate, WittVector.coeff_mk, dif_pos hj']
    refine generator_mem_submodule_filtration _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_loc_11712 : ∀ l, GradedFractionGenerators p m Φ ω (γ l) (lift_witt_coordinates_1 ρ x v A l) := by
    rintro (s | i)
    · exact h_loc_19247 (.inl s)
    · have hT := (GradedFractionGenerators.exists_eval_sub_eq_sum hSub hΦ (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) (witt_row_polynomial v A) hK hx
        (Int.natCast_nonneg Γ) h_loc_19247 (ρ i)).2
      show GradedFractionGenerators p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a ha => ?_
        have h0 : GradedFractionGenerators p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (v l a)) :=
          GradedFractionGenerators.pol_100 hSub hΦ _ _ fun l _ =>
            GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ (GradedFractionGenerators.eval hSub hΦ _ _ hK hx _) (hS _))
        exact GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ h0 (h_loc_15520 a (Finset.mem_compl.1 ha)))
      · refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => ?_
        exact GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ (h_loc_17045 (i, a)) (h_mem_848 a a.2))
  have hM := GradedFractionGenerators.graded_witt_substitution_bound hSub hΦ γ (lift_witt_coordinates_1 ρ x v A) h_loc_11712 I' I
  have h0 := nonneg_weight_of_coeff_ne_zero hM h
  rw [relation_term_weight_bound_1 hΓ A I, sum_relation_term_weight_bound hΓ I'] at h0
  omega

end w_arith.FixedDegree_1.PolynomialRelations_6
