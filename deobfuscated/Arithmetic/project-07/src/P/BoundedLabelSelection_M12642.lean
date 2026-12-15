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
variable {R X Λ C T fin_200 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype fin_200] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → BoundedLatticePairs l) → DifferentialHeightData}

lemma lie_104 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    Mie_100 s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).complexity_select_option (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma bou_102 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → BoundedLatticePairs l) → DifferentialHeightData) → Option Λ) (g : ((Λ → BoundedLatticePairs l) → DifferentialHeightData) → Option (Option (Option T)) → F) :
    Mie_100 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((pri_108 v c).complexity_select_option (hst v) sl g).le hs fun _ => rfl

lemma lab_100 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    Mie_100 s fun κ (_ : Unit) => algebraic_independent_of_adjoin_eq_top (signed_incidence (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun u _ => algebraic_independent_of_adjoin_eq_top (u ≠ 1)
  · exact lie_104 hst hs v i fun u => algebraic_independent_of_adjoin_eq_top (u ≠ none)
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun _ _ => algebraic_independent_of_adjoin_eq_top ((none : Option T) ≠ none)
  · exact lie_104 hst hs v i fun u => algebraic_independent_of_adjoin_eq_top (u.join ≠ none)

lemma enc_100 (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (van_200 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : RootCorootAxioms analytic_growth_bound_of_local_estimates l (a + 1) J ⊕ U) :
    Mie_100 s fun κ (_ : Unit) => Sum.elim (extended_coordinate_function e cd (st v · κ) (op v · κ) cl j) (van_200 (integrable_on_norm_sub_sq (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun u _ => differential_height_vector e cd u k
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun u _ => differential_height_array e cd u k
  · exact bou_102 hst pri_108 hs v c (lattice_choice_indices e cd · k.1) fun u o => cl (if o = some none then none else lattice_choice_indices e cd u k.1) k.2
  · exact bou_102 hst pri_108 hs v c (fun _ => none) fun _ _ => van_200 none k
  · exact lie_104 hst hs v i fun _ => 0
  · exact lie_104 hst hs v i fun _ => 0
  · exact lie_104 hst hs v i fun _ => cl (some i) k.2
  · exact lie_104 hst hs v i fun u => van_200 u.join k

lemma fro_100 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card fin_200 * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (abv_100 : card S + card U ≤ q) :
    card ((Σ j, Pad_200 fin_200 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (fin_200 × ((residue_finset J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ residue_family_1 J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h_loc_4349 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card fin_200 * card (residue_finset J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using ana_101 (by omega)).trans
      (by simp))
  have c2 : card (residue_family_1 J M) ≤ card (residue_finset J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (ana_101 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have curve_point_vanishing_of_fiber_hypotheses : card fin_200 * card (residue_family_1 J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mul_le_mul_pow_add c1 (valuation_mul_le_of_le_one_1 le_rfl))
  have integer_ring_criterion_of_saturation : card (Σ j, Pad_200 fin_200 J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have curve_point_bound_of_auxiliary_bounds := le_refl (N * q ^ (10 * 100))
  have valuation_extension_of_approximation : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have polynomial_reduction_of_finite_count : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card fin_200),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card fin_200), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card fin_200 * card (residue_finset J M) = A, card fin_200 * card (residue_family_1 J M) = B,
    card (Σ j, Pad_200 fin_200 J M j) = D at *
  nb

lemma label_encoding_separation (hst : ∀ v i, bou_103 m (2 ^ m) (st v i)) (pri_108 : ∀ v c, bou_103 m (2 ^ m) (op v c)) (blo_104 : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {van_200 : Option T → U → F}
    (hd : van_200 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card fin_200 * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (abv_100 : card (RootCorootAxioms analytic_growth_bound_of_local_estimates l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h_loc_9582 : 10 ^ 5 ≤ q)
    (h_loc_102 : 2 * N ≤ 2 ^ σ) (hlo_156 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Mie_100 (N * q ^ 1020) fun κ (y : fin_200 × (MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1) ⊕ residue_family_1 J M × U)) =>
      y.2.elim (minimal_pole_value e cd γ (st · · κ) (op · · κ) cl y.1) fun z => van_200 (lookup_entry γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have h_loc_17516 : 2 ^ J = 2 ^ m * 2 := by rw [blo_104, pow_succ]
  have h_le_6935 : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_loc_4349 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have int_109 : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (padic_matrix_norm_le_one (by omega))
  have hlo_127 := ass_100 (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => signed_incidence (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (extended_coordinate_function e cd (st v · κ) (op v · κ) cl j) (van_200 (integrable_on_norm_sub_sq (st v · κ) j)))
    (lab_100 hst pri_108 int_109) (enc_100 e cd hst pri_108 int_109 cl van_200) (Pad_200 fin_200 J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((weighted_frobenius_card hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h_loc_102 hlo_156
  refine (hlo_127.comp (Mie_100.lie_100 fun y => Mie_100.lie_101 (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (fro_100 hγ h3 h5 abv_100) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [minimal_pole_value, lookup_index, Sum.elim_inl]
    cases select_player_value γ (signed_incidence (st · · κ) (op · · κ)) (Pad_200 fin_200 J M) _
    · rfl
    · simp only [Option.elim_some]
      cases height_bound_of_cm_count (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [lookup_entry, lookup_index, Sum.elim_inr, fin_of_nat_val_eq hγ _ true]
    cases select_player_value γ (signed_incidence (st · · κ) (op · · κ)) (Pad_200 fin_200 J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases height_bound_of_cm_count (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
