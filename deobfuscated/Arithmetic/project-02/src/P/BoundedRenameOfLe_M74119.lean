module
public import P.LevelLeOfParameterSubset_M89751

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace integral_closure_condition_3

private theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded_1 b P) : Bounded_1 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem alg_of_size_of_comp_injective {κ ι K : Type} [CommRing K] {g : ℕ} {y : ι → K} {φ : κ → ι}
    (hφ : Function.Injective φ) {x : K} (h : Alg_102 g (y ∘ φ) x) : Alg_102 g y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  have heq : (fun o : Option ι => o.elim x y) ∘ Option.map φ = fun o => o.elim x (y ∘ φ) := by
    funext o
    cases o <;> rfl
  refine ⟨rename (Option.map φ) H, fun h0 => h_ne_zero_173 (rename_injective _ (Option.map_injective hφ) ?_),
    bounded_rename_of_le (Option.map_injective hφ) h_loc_24104, ?_⟩
  · rw [h0, map_zero]
  · rw [aeval_rename, heq]
    exact hH

private theorem integral_projective_family_of_reindex {M ι κ : Type} [Field M] [CharZero M] {O : ValuationSubring M} {S S' : Set M}
    {ξ : ι → M} {coordinate_values : κ → M} {R : Subalgebra ℚ M} (h : IntegralProjectiveFamily O S ξ R) (hS : S' ⊆ S)
    (hξ : ∀ j, ∃ l, ξ j = coordinate_values l) : IntegralProjectiveFamily O S' coordinate_values R := by
  obtain ⟨hfg, hO, hmem, hD⟩ := h
  refine ⟨hfg, hO, fun s hs => hmem s (hS hs), fun D h_ne_zero_305 => ?_⟩
  obtain ⟨h₁, h₂⟩ := hD D fun j => by
    obtain ⟨l, hl⟩ := hξ j
    rw [hl]
    exact h_ne_zero_305 l
  exact ⟨h₁, fun s hs => h₂ s (hS hs)⟩

private theorem mem_bot_of_empty_variables {M σ : Type} [Field M] [CharZero M] [IsEmpty σ] {g : ℕ} {w : σ → M} {x : M}
    (h : Quo_100 g w x) : x ∈ (⊥ : Subalgebra ℚ M) := by
  obtain ⟨A, B, -, -, hB, hAB⟩ := h
  rw [eq_C_of_isEmpty A, eq_C_of_isEmpty B, aeval_C, aeval_C] at *
  simp only [algebraMap_int_eq, eq_intCast] at hB hAB
  have hx : x = ((A.coeff 0 / B.coeff 0 : ℚ) : M) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact hAB)
  rw [hx]
  exact Algebra.mem_bot.2 ⟨_, eq_ratCast _ _⟩

private theorem integral_projective_family_of_bounded_quotients {M σ ι : Type} [Field M] [CharZero M] [IsEmpty σ] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O) (g : ℕ) (w : σ → M) (ξ : ι → M) :
    IntegralProjectiveFamily O {x | Quo_100 g w x} ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ M M) (r : M), r ∈ (⊥ : Subalgebra ℚ M) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ => mem_bot_of_empty_variables hs, fun D _ => ⟨fun r hr => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (mem_bot_of_empty_variables hs), zero_div]
    exact isIntegral_zero

end integral_closure_condition_3

open integral_closure_condition_3 in
theorem integral_closure_condition_2 : LogarithmicHeights_1.integral_closure_condition_3 := by
  intro a G G' hG hG' hAlg h_loc_22093 M _ _ _ O n g t hq ht hn
  classical
  have exists_residue_derivation_bounds : ∀ k ≤ n, ∀ h, ∃ (α : Fin n → M) (R : Subalgebra ℚ M),
      (∀ j : Fin n, (j : ℕ) < k →
        Alg_102 (G^[2 * k] h) (fun l : {l : Fin n // (l : ℕ) < j} => t l) (α j)) ∧
      IntegralProjectiveFamily O {x | Alg_102 h (fun l : {l : Fin n // (l : ℕ) < k} => t l) x}
        (fun l : {l : Fin n // (l : ℕ) < k} => t l - α l) R := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have : IsEmpty {l : Fin n // (l : ℕ) < 0} := ⟨fun l => Nat.not_lt_zero _ l.2⟩
      obtain ⟨R, hR⟩ := hAlg M {l : Fin n // (l : ℕ) < 0} {l : Fin n // (l : ℕ) < 0} O n h t Subtype.val
        (fun l => t l - (0 : Fin n → M) l) ⊥ hq ht hn Subtype.val_injective (integral_projective_family_of_bounded_quotients O hq _ _ _)
      exact ⟨0, R, fun j hj => absurd hj (Nat.not_lt_zero _), hR⟩
    | succ k ih =>
      intro hk h
      obtain ⟨α, R, h_loc_16003, hR⟩ := ih (by omega) (G (G h))
      let transfer_of_algebraic_independent_images : Fin n := ⟨k, by omega⟩
      let e : Option {l : Fin n // (l : ℕ) < k} → Fin n := fun o => o.elim transfer_of_algebraic_independent_images Subtype.val
      have he : Function.Injective e := by
        rintro (_ | a) (_ | b) hab
        · rfl
        · have : k = (b : Fin n) := congrArg Fin.val hab
          exact absurd b.2 (by omega)
        · have : ((a : Fin n) : ℕ) = k := congrArg Fin.val hab
          exact absurd a.2 (by omega)
        · exact congrArg some (Subtype.ext hab)
      obtain ⟨β, R₁, hβ, hR₁⟩ := h_loc_22093 M {l : Fin n // (l : ℕ) < k} {l : Fin n // (l : ℕ) < k} O (G h) (t ∘ e)
        (fun l => t l - α l) R (ht.1.comp e he) hR
      obtain ⟨R₂, hR₂⟩ := hAlg M _ _ O n h t e _ R₁ hq ht hn he hR₁
      refine ⟨Function.update α transfer_of_algebraic_independent_images β, R₂, fun j hj => ?_, integral_projective_family_of_reindex hR₂ ?_ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (fun h' => by rw [h'] at hj; exact lt_irrefl _ hj)]
          have hsize : G^[2 * (k + 1)] h = G^[2 * k] (G (G h)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rfl
          rw [hsize]
          exact h_loc_16003 j hj
        · have hj' : j = transfer_of_algebraic_independent_images := Fin.ext hj
          subst hj'
          rw [Function.update_self]
          exact alg_111 (hG.maj_100 (i := 2) (by omega) le_rfl) hβ
      · intro x hx
        let φ : {l : Fin n // (l : ℕ) < k + 1} → Option {l : Fin n // (l : ℕ) < k} :=
          fun l => if hl : (l : ℕ) < k then some ⟨l, hl⟩ else none
        have h_loc_1601 : ∀ l, e (φ l) = l := by
          intro l
          simp only [φ]
          split_ifs with hl
          · rfl
          · show transfer_of_algebraic_independent_images = (l : Fin n)
            exact Fin.ext (show k = ((l : Fin n) : ℕ) by have := l.2; omega)
        have hφ : Function.Injective φ := fun l m hlm => Subtype.ext (by rw [← h_loc_1601 l, ← h_loc_1601 m, hlm])
        have hcomp : (t ∘ e) ∘ φ = fun l : {l : Fin n // (l : ℕ) < k + 1} => t l := by
          funext l
          simp only [Function.comp_apply, h_loc_1601]
        exact alg_of_size_of_comp_injective hφ (hcomp ▸ hx)
      · rintro (_ | m)
        · refine ⟨⟨transfer_of_algebraic_independent_images, Nat.lt_succ_self k⟩, ?_⟩
          show (t ∘ e) none - β = t transfer_of_algebraic_independent_images - Function.update α transfer_of_algebraic_independent_images β transfer_of_algebraic_independent_images
          rw [Function.update_self]
          rfl
        · refine ⟨⟨m, Nat.lt_succ_of_lt m.2⟩, ?_⟩
          have hm : (m : Fin n) ≠ transfer_of_algebraic_independent_images := fun h' =>
            absurd (congrArg Fin.val h') (show ((m : Fin n) : ℕ) ≠ k from m.2.ne)
          show t m - α m = t m - Function.update α transfer_of_algebraic_independent_images β m
          rw [Function.update_of_ne hm]
  obtain ⟨α, R, h_loc_16003, hR⟩ := exists_residue_derivation_bounds n le_rfl g
  refine ⟨α, R, fun j => ?_, integral_projective_family_of_reindex hR (fun x hx => ?_) fun l => ⟨l, rfl⟩⟩
  · have hsize : G^[2 * n] g ≤ G' g :=
      (hG.maj_100 (by omega) le_rfl).trans (hG' g)
    refine alg_of_size_of_comp_injective (φ := fun l : Set.Iio j => (⟨l, Set.mem_Iio.1 l.2⟩ : {l : Fin n // (l : ℕ) < j}))
      (fun l m hlm => Subtype.ext (congrArg Subtype.val hlm)) ?_
    exact alg_111 hsize (h_loc_16003 j j.isLt)
  · exact alg_of_size_of_comp_injective (φ := fun j : Fin n => (⟨j, j.isLt⟩ : {l : Fin n // (l : ℕ) < n}))
      (fun l m hlm => congrArg Subtype.val hlm) hx

end w_arith.LogarithmicHeights_1
