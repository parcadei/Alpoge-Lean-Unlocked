import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace polynomial_valuation_condition_holds_5

theorem eqo_102 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : eta_100 a = eta_100 b) (h2 : sum_109 a = sum_109 b) :
    a = b := by
  simp only [eta_100, sum_109, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem sup_comp_equiv {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_quadruple_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  exact sup_comp_equiv σ (fun i => w (u i))

theorem valuation_invariant_perm (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, valuation_quadruple_perm]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact sup_comp_equiv _ _

theorem generic_fiberwise_relations_comp_perm {D : Derivation K F F} {u : Fin 4 → F} (h : w_arith.LevelSeven_1.Com_101 D u)
    (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, hij⟩ := h.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem direction_weight_lt_one [CharZero K] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have eva_108 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.wei_121 2 := by
    refine eqo_102 ((Valuation.ne_zero_iff _).2 eva_108) ((Valuation.ne_zero_iff _).2 eva_108)
      (S.size d 2) ?_
    rw [hc, S.sum_compl_eq_zero_1]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end polynomial_valuation_condition_holds_5

theorem polynomial_valuation_condition_holds_5 : polynomial_valuation_condition_45 := by
  intro h_loc_15387 h_le_634 height_bound hO h_loc_8139 K F _ _ _ _ _ D u hme_100 S q0 q hb eq_zero_of_rat_mul_integral hf
  have h0 : S.wei_121 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases hei_109 : wit_100 D S.wei_121 S.δ0 q0 u
  · by_cases hz : exists_transformed_value_lt_threshold D S.wei_121 u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have weight_orthogonality_symm := (h_loc_15387 K F D u hme_100 S.wei_121 S.δ0 q0 h0 S.mul_vec_projection eq_zero_of_rat_mul_integral).2.1
      have h_loc_10622 := polynomial_valuation_condition_holds_5.generic_fiberwise_relations_comp_perm hme_100 σ
      have h_loc_3292 : wit_100 D S.wei_121 S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [weight_orthogonality_symm σ]
        exact hei_109 (σ * τ) E hE
      have hnn : o153732 D S.wei_121 (u ∘ σ) < f670928 D S.wei_121 (u ∘ σ) := by
        rw [polynomial_valuation_condition_holds_5.valuation_invariant_perm]
        exact hi
      obtain ⟨f, hf1, hf2, h_loc_17662⟩ := (h_loc_8139 K F D (u ∘ σ) h_loc_10622 S q0 q hb eq_zero_of_rat_mul_integral hf h_loc_3292 hnn).1
      refine ⟨f, hf1, fun d => ?_, h_loc_17662⟩
      have e := (h_loc_15387 K F D u hme_100 (S.w d) (S.δ d) (q d) (polynomial_valuation_condition_holds_5.direction_weight_lt_one S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold finsum_over_fiber_eq_base_add_ite at h ⊢
      rwa [e] at h
    · by_cases ho : pair_sum_valuation_lt_threshold S.wei_121 u
      · exact (hO K F D u hme_100 S q0 q hb eq_zero_of_rat_mul_integral hf hei_109 hz ho).1
      · exact (height_bound K F D u hme_100 S q0 q hb eq_zero_of_rat_mul_integral hf hei_109 hz ho).1
  · exact h_le_634 K F D u hme_100 S q0 q hb eq_zero_of_rat_mul_integral hf hei_109

end w_arith.LevelSeven_1
