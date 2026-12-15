import P.ExistsIterateCloseToConstant_M09754
import P.ExistsUniformTraceBound_M57288

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1

namespace mv_polynomial_specialization_1

def exists_polynomial_lift_with_support (ρ : ℕ → ℕ) (c : Sea_100) : Sea_100 := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : Sea_100) : Sea_100 := c.map fun m => (m.1, t :: m.2)

def tendsto_of_flat_valuation_transfer : Sea_100 := [(false, [])]

def IsSaturated_1 (E : List Sea_100) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem lift_val_eq_comp {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : Sea_100) (z : ℕ → R) :
    (exists_polynomial_lift_with_support ρ c).val z = c.val (z ∘ ρ) := by
  simp [exists_polynomial_lift_with_support, Sea_100.val, Function.comp_def]

theorem val_pre {R : Type} [CommRing R] (t : ℕ) (c : Sea_100) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, Sea_100.val]
  | cons m c ih =>
    simp only [pre, Sea_100.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem val_184 {R : Type} [CommRing R] (p q : Sea_100) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [Sea_100.val]

theorem val_100 {R : Type} [CommRing R] (z : ℕ → R) : tendsto_of_flat_valuation_transfer.val z = 1 := by
  simp [tendsto_of_flat_valuation_transfer, Sea_100.val]

theorem search_value_neg_one {R : Type} [CommRing R] (z : ℕ → R) : Sea_100.val z [(true, [])] = -1 := by
  simp [Sea_100.val]

theorem map_mem_valuation_subring_of_integral {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : Sea_100) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [Sea_100.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem aeval_constant_tuple (c : Sea_100) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := map_mem_valuation_subring_of_integral (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem interleave_even_1 (x y : ℕ → ℂ) (k : ℕ) : exists_iterate_close_to_constant x y (2 * k) = x k := by
  unfold exists_iterate_close_to_constant; split_ifs with h
  · congr 1; omega
  · omega

theorem interleave_odd (x y : ℕ → ℂ) (k : ℕ) : exists_iterate_close_to_constant x y (2 * k + 1) = y k := by
  unfold exists_iterate_close_to_constant; split_ifs with h
  · omega
  · congr 1; omega

theorem interleave_even_odd_1 (u : ℕ → ℂ) : exists_iterate_close_to_constant (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold exists_iterate_close_to_constant; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem interleave_comp_ring_hom (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : exists_iterate_close_to_constant (σ ∘ x) (σ ∘ y) = σ ∘ exists_iterate_close_to_constant x y := by
  funext j; unfold exists_iterate_close_to_constant; simp only [Function.comp]; split_ifs <;> rfl

theorem saturated_nil (z : ℕ → ℂ) : IsSaturated_1 [] z := by simp [IsSaturated_1]

theorem saturated_singleton_iff_1 (c : Sea_100) (z : ℕ → ℂ) : IsSaturated_1 [c] z ↔ c.val z = 0 := by simp [IsSaturated_1]

theorem saturated_cons_iff (c : Sea_100) (E : List Sea_100) (z : ℕ → ℂ) : IsSaturated_1 (c :: E) z ↔ c.val z = 0 ∧ IsSaturated_1 E z := by
  simp [IsSaturated_1]

theorem saturated_map_iff (ρ : ℕ → ℕ) (E : List Sea_100) (z : ℕ → ℂ) : IsSaturated_1 (E.map (exists_polynomial_lift_with_support ρ)) z ↔ IsSaturated_1 E (z ∘ ρ) := by
  simp only [IsSaturated_1, List.forall_mem_map, lift_val_eq_comp]

theorem saturated_flat_map_iff {β : Type} (l : List β) (g : β → List Sea_100) (z : ℕ → ℂ) :
    IsSaturated_1 (l.flatMap g) z ↔ ∀ b ∈ l, IsSaturated_1 (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem computable_polynomial_lift {ρ : α × ℕ → ℕ} {c : α → Sea_100} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => exists_polynomial_lift_with_support (fun j => ρ (a, j)) (c a) :=
  ind_102.val_166.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (ind_102.val_166.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem computable_map_polynomial_lift {ρ : α × ℕ → ℕ} {E : α → List Sea_100} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (exists_polynomial_lift_with_support fun j => ρ (a, j)) :=
  ind_102.val_166.map hE (h := fun a c => exists_polynomial_lift_with_support (fun j => ρ (a, j)) c)
    (computable_polynomial_lift (ρ := fun p : (α × Sea_100) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem computable_pre_fixed {t : ℕ} {c : α → Sea_100} (hc : Computable c) : Computable fun a => pre t (c a) :=
  ind_102.val_166.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end mv_polynomial_specialization_1

end w_arith.SearchHeights_1
