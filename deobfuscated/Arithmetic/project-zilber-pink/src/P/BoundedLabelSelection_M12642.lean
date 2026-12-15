module

public import P.PadicFrobeniusLift_M44394

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SeparatedPrimeScales
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {l a analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1)) (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F)
variable {R X Λ C T fin_200 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype fin_200] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → BoundedLatticePairs l) → DifferentialHeightData}

lemma lie_104 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    Mie_100 s fun κ (_ : Unit) => g (st v i κ) :=
  (bou_103.complexity_select_option (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma bou_102 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → BoundedLatticePairs l) → DifferentialHeightData) → Option Λ)
    (g : ((Λ → BoundedLatticePairs l) → DifferentialHeightData) → Option (Option (Option T)) → F) :
    Mie_100 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (bou_103.complexity_select_option (pri_108 v c) (hst v) sl g).le hs fun _ => rfl

lemma lab_100 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    Mie_100 s fun κ (_ : Unit) => algebraic_independent_of_adjoin_eq_top (signed_incidence (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun w _ => algebraic_independent_of_adjoin_eq_top (w ≠ 1)
  · exact lie_104 hst hs v i fun o => algebraic_independent_of_adjoin_eq_top (o ≠ none)
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun _ _ => algebraic_independent_of_adjoin_eq_top ((none : Option T) ≠ none)
  · exact lie_104 hst hs v i fun o => algebraic_independent_of_adjoin_eq_top (o.join ≠ none)

lemma enc_100 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (van_200 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : RootCorootAxioms analytic_growth_bound_of_local_estimates l (a + 1) J ⊕ U) :
    Mie_100 s fun κ (_ : Unit) =>
      Sum.elim (extended_coordinate_function e cd (st v · κ) (op v · κ) cl j) (van_200 (integrable_on_norm_sub_sq (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun w _ => differential_height_vector e cd w k
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun w _ => differential_height_array e cd w p
  · exact bou_102 hst pri_108 hs v c (fun w => lattice_choice_indices e cd w p.1)
      fun w o => cl (if o = some none then none else lattice_choice_indices e cd w p.1) p.2
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun _ _ => van_200 none u
  iterate 2 exact lie_104 hst hs v i fun _ => 0
  · exact lie_104 hst hs v i fun _ => cl (some i) p.2
  · exact lie_104 hst hs v i fun o => van_200 o.join u

lemma fro_100 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card fin_200 * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (abv_100 : card S + card U ≤ q) :
    card ((Σ j, Pad_200 fin_200 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (fin_200 × ((residue_finset J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ residue_family_1 J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have h_le_5821 : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have blo_104 : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (residue_finset J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (residue_family_1 J M) ≤ card (residue_finset J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : residue_finset J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans h_le_5821.le)
  have h_inj_58 : card fin_200 * card (residue_finset J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card fin_200) hP, Nat.mul_le_mul h3 blo_104]
  have : card fin_200 * card (residue_family_1 J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card fin_200) hS, Nat.mul_le_mul_right q h_inj_58]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, Pad_200 fin_200 J M j) = card fin_200 * card (residue_finset J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card fin_200), ← mul_assoc (card fin_200), ← mul_assoc (card fin_200)]
  nb

lemma label_encoding_separation (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c))
    (blo_104 : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {van_200 : Option T → U → F} (hd : van_200 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card fin_200 * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (abv_100 : card (RootCorootAxioms analytic_growth_bound_of_local_estimates l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h_loc_9582 : 10 ^ 5 ≤ q)
    (h_loc_102 : 2 * N ≤ 2 ^ σ) (hlo_156 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Mie_100 (N * q ^ 1020) fun κ (y : fin_200 × (MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1) ⊕ residue_family_1 J M × U)) =>
      y.2.elim (minimal_pole_value e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => van_200 (lookup_entry γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have h_ne_zero_646 : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_le_5821 : 2 ^ J = 2 * 2 ^ m := by rw [blo_104, pow_succ, mul_comm]
  have parabolic_lie_automorphism_iff_real : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul parabolic_lie_automorphism_iff_real.le parabolic_lie_automorphism_iff_real.le, Nat.mul_le_mul_right (q * q) h_loc_9582])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hlo_127 := ass_100 (q := q ^ 10) _ _ (lab_100 hst pri_108 hs) (enc_100 e cd hst pri_108 hs cl van_200)
    (Pad_200 fin_200 J M) hγ (by simp; omega) (fun j => by simpa using (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans h_ne_zero_646) (by rw [Fintype.card_sum]; omega) (h7.trans h_ne_zero_646) (h_loc_9582.trans h_ne_zero_646) h_loc_102 hlo_156
  let r : fin_200 × (MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1) ⊕ residue_family_1 J M × U) →
      (Σ j, Pad_200 fin_200 J M j) × Bool × Fin (2 ^ J * γ + 1) × (RootCorootAxioms analytic_growth_bound_of_local_estimates l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (Mie_100.comp hlo_127 (Mie_100.lie_100 fun y => Mie_100.lie_101 (κ := Unit) (fun _ => r y) fun w => w ())).le
    (fro_100 hγ h3 h5 abv_100) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, minimal_pole_value, lookup_entry, lookup_index, Sum.elim_inl, Sum.elim_inr, fin_of_nat_val_eq hγ _ true] <;>
    cases select_player_value γ (signed_incidence (st · · κ) (op · · κ)) (Pad_200 fin_200 J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases height_bound_of_cm_count (signed_incidence (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
