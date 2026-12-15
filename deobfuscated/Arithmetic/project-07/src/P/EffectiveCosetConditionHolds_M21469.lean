module
public import P.PolynomialSizeBounds_M51912
public import P.EffectiveFormBoundMono_M12659

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open AbcStatement_1 MvPolynomial PolynomialDegree_8
private theorem pow_le_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem card_support_le_of_homogeneous {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((exponent_le_sum m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem rename_monomial_eq_mul_aeval {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem exists_etale_refinement {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : RationalShadowApproximation σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.Pol_100 g) (h_loc_14065 : S.EtaleSolution c t) (hE : Exceptional_1 g (S.exists_embedding_transcendental_image c t)) :
    ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 b ∧ S'.EtaleSolution c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with h_loc_10744
  have hK : Bounded_1 g K := (bounded_rename_iff hinj).2 h_loc_24104
  have hK0 : K ≠ 0 := fun h => h_ne_zero_173 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have h_loc_21352 : aeval (Sum.elim c t) K = 0 := by
    rw [h_loc_10744, aeval_rename, Sum.elim_comp_map]
    exact h_loc_9833
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => pderiv_rename_eq_zero_1
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have h_le_363 : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => pderiv_rename_eq_zero_1
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have h_loc_2451 : ∀ ℓ : List (S.γ ⊕ σ), polynomial_pair_eval ℓ K ≠ 0 → Bounded_1 (g + g * g) (polynomial_pair_eval ℓ K) :=
    fun ℓ h => effective_form_bound_mono (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((length_le_total_degree_of_ne_zero h).trans hK.1)) _) (bounded_pair_eval hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, h_ne_zero_449, h_loc_17165⟩ := exists_nonzero_iterated_partial_constant hK0
    have h_mem_558 : ((polynomial_pair_eval (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) wed_100
      · exact ⟨u, rfl⟩
      · exact absurd (h_loc_17165 s) (pderiv_ne_zero_of_mem_vars (Finset.mem_coe.1 wed_100))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective h_mem_558
    have hqb : Bounded_1 (g + g * g) q :=
      (bounded_rename_iff Sum.inl_injective).1 (hq ▸ h_loc_2451 _ h_ne_zero_449)
    have h_loc_14663 : q.totalDegree ≤ g := by
      rw [← total_degree_rename_injective_1 Sum.inl_injective, hq]
      exact (total_degree_iterated_pderiv_le _ _).trans hK.1
    have tan_101 : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact h_ne_zero_449 hq.symm
    have h_mem_2319 : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, pderiv_iterated_partial, hKU u hu, iterated_pderiv_zero,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (polynomial_pair_eval (ℓ.map Sum.inr) K) = 0 := by
        rw [← aeval_partial_specialization_1, pair_eval_specialization, hμ, iterated_pderiv_zero, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨h_arg_7479, a, ha, h_arg_9346⟩ := exists_nonzero_constant_derivative tan_101
    obtain ⟨galois_coordinate_eq, u, hu, hU', h0, h1⟩ := exists_derivative_of_vanishing h_mem_2319 hqz (ℓ := h_arg_7479) (by
      rw [h_arg_9346, aeval_C]
      simpa using ha)
    have h_ne_zero_368 : polynomial_pair_eval galois_coordinate_eq q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : Bounded_1 b (polynomial_pair_eval galois_coordinate_eq q) := effective_form_bound_mono (by
      have := Nat.mul_le_mul_left g ((length_le_total_degree_of_ne_zero h_ne_zero_368).trans h_loc_14663)
      omega) (bounded_pair_eval hqb h_loc_14663 galois_coordinate_eq)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (polynomial_pair_eval galois_coordinate_eq q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => effective_form_bound_mono (by omega) (hS.2.2 i)⟩,
      ⟨partial_derivative_on_coordinates h_loc_14065.1 hu hU' h0 h1, h_loc_14065.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using effective_form_bound_mono (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := exists_nonzero_constant_derivative hμ
    have h_loc_7761 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← pderiv_specialize, h_le_363 l hl, map_zero]
    have h_loc_16723 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [aeval_partial_specialization_1, h_loc_21352]
    have com_102 : aeval t (polynomial_pair_eval ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨galois_coordinate_eq, j, hj, hT', h0, h1⟩ := exists_derivative_of_vanishing h_loc_7761 h_loc_16723 com_102
    rw [← pair_eval_specialization] at hT' h0 h1
    have hlo_118 : polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => effective_form_bound_mono (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨h_loc_14065.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using effective_form_bound_mono (by omega) (h_loc_2451 _ hlo_118)
      · simpa [Function.update_of_ne hi] using effective_form_bound_mono (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change polynomial_coordinate_family_condition (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact partial_derivative_on_coordinates h_loc_14065.2 hj hT' h0 h1

private theorem etale_solution_size_bound {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : RationalShadowApproximation σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.Pol_100 g) (h_loc_14065 : S.EtaleSolution c t) {r : ℝ} (hr : bounded_field_coordinates g r fun i : S.T => t i) :
    ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 b ∧ S'.EtaleSolution c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_arg_9240, h_loc_9833⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (card_support_le_of_homogeneous h_loc_10253).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans h_loc_10253
  have hPb : Bounded_1 ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (sum_101 _ _).trans ?_⟩
    have h1 : ∀ m : H.support, mvp_100 (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, absolute_size_monomial_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← rename_monomial_eq_mul_aeval]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    h_ne_zero_173 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_loc_16723 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact h_loc_9833
  have h_loc_7761 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    pderiv_rename_eq_zero_1 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := exists_nonzero_constant_derivative hμ0
  have com_102 : aeval t (polynomial_pair_eval ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨galois_coordinate_eq, j, hj, hT', h0, h1⟩ := exists_derivative_of_vanishing h_loc_7761 h_loc_16723 com_102
  rw [← hPc, ← pair_eval_specialization] at hT' h0 h1
  have hlo_118 : polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : Bounded_1 b (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) P) := effective_form_bound_mono (by
    have := Nat.mul_le_mul_left (g + 1) ((length_le_total_degree_of_ne_zero hlo_118).trans hPdeg)
    omega) (bounded_pair_eval hPb hPdeg _)
  have is_unit_of_matrix_base_change : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨polynomial_relation_disjoint_sum h_loc_14065.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (bounded_rename_iff Sum.inl_injective).2 (effective_form_bound_mono (by omega) (hS.2.1 k))
    · exact bounded_zero_1 b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (bounded_rename_iff is_unit_of_matrix_base_change).2 (effective_form_bound_mono (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change polynomial_coordinate_family_condition (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (polynomial_pair_eval (galois_coordinate_eq.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact partial_derivative_on_coordinates h_loc_14065.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (h_arg_9240 m)

theorem effective_coset_condition_holds : effective_coset_condition_4 := by
  intro G G' hG g σ F _ _ _ S c t hσ hS h_loc_14065
  have hb := pow_le_of_lift hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => exists_etale_refinement S c t (by nlinarith) hS h_loc_14065 hE,
    fun r hr => etale_solution_size_bound S c t (by nlinarith) hσ hS h_loc_14065 hr⟩

end w_arith.V.EffectiveForm_1
