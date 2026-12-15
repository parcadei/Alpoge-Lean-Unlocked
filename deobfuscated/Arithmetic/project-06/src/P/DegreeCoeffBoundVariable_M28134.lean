import P.SumFinFilterLtEqRange_M01826

noncomputable section
namespace w_arith.V.number_field_polynomial_2.height_conjecture_reduction
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)

private lemma aeval_substitution {π ι K : Type} [Field K] (p : π → K) (w : ι → K) (F : MvPolynomial (π ⊕ ι) ℤ) :
    aeval w (subst p F) = aeval (Sum.elim p w) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst, map_mul] at hF ⊢
    rw [hF]
    rcases i with k | j <;> simp

private lemma pderiv_aeval_sum_inr {π ι K : Type} [Field K] (p : π → K) (F : MvPolynomial (π ⊕ ι) ℤ) (j : ι) :
    pderiv j (subst p F) = subst p (pderiv (.inr j) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst] at hF ⊢
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, hF]
    rcases i with k | l <;> simp [Pi.single_apply]

private lemma bounded_rename_of_le {α β : Type} {g : ℕ} {e : α → β} (he : Function.Injective e) {P : MvPolynomial α ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le e P).trans hP.1, ?_⟩
  rw [support_rename_of_injective he, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective he h]
  simpa [coeff_rename_mapDomain e he] using hP.2

private lemma degree_coeff_bound_variable {α : Type} {g : ℕ} (h : 1 ≤ g) (i : α) : Bounded_1 g (X i : MvPolynomial α ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact h, ?_⟩
  simpa [support_X, coeff_X] using Nat.one_le_two_pow

variable {σ ν : Type} [Fintype σ] [Fintype ν] (d r : ℕ) (R : Fin r → MvPolynomial (Option σ) ℤ) (n : σ → ℕ)
  (f : ν → Fin r)

def presentation_relation : σ ⊕ ν → MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ
  | .inl s => sum_indexed_coordinate_polynomial d (n s) s (.inl s)
  | .inr u => rename .inr (rename (fun o : Option σ => o.elim (.inr u) .inl) (R (f u)))

omit [Fintype σ] [Fintype ν] in
theorem bounded_presentation_relation (hB : bombieri_lang_height_conjecture_1) {g : ℕ} (hn : ∀ s, n s ≤ d) (hR : ∀ l, Bounded_1 g (R l))
    (hg : 2 * d + 1 ≤ g) (i : σ ⊕ ν) : Bounded_1 g (presentation_relation d r R n f i) := by
  have h_loc_25116 := fun (α β : Type) (P : MvPolynomial α ℤ) => (hB α β g g P 0).2.2.2.2.2.2.2.2.2.1
  rcases i with s | u
  · exact (hB _ Unit (2 * d + 1) g (sum_indexed_coordinate_polynomial d (n s) s (Sum.inl s) : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) 0).1 hg
      (auxiliary_polynomial_bounded d hB (hn s) s _)
  · exact h_loc_25116 _ _ _ (h_loc_25116 _ _ _ (hR _) _) _

theorem polynomial_system_of_nonzero_partials {K : Type} [Field K] (p : σ × Fin d → K) (w : σ ⊕ ν → K)
    (stable_subspace_of_commuting_span : ∀ s, aeval (Sum.elim p w) (sum_indexed_coordinate_polynomial d (n s) s (.inl s)) = 0)
    (h_loc_21585 : ∀ s, aeval (Sum.elim p w) (pderiv (.inr (.inl s)) (sum_indexed_coordinate_polynomial d (n s) s (.inl s))) ≠ 0)
    (hR : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (R (f u)) = 0)
    (hR' : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (pderiv none (R (f u))) ≠ 0) :
    polynomial_coordinate_family_condition ∅ (fun i => subst p (presentation_relation d r R n f i)) w := by
  classical
  have key : ∀ (F : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) (l : σ ⊕ ν),
      aeval w (pderiv l (subst p F)) = aeval (Sum.elim p w) (pderiv (.inr l) F) := fun F l => by
    rw [pderiv_aeval_sum_inr, aeval_substitution]
  have hinj : ∀ u : ν, Function.Injective (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) := by
    intro u o o' h
    rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u : ν, (Sum.elim p w ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) =
      fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl) := by
    intro u; funext o; rcases o with _ | s <;> rfl
  refine ⟨fun i _ => ?_, fun v _ wed_100 => ?_⟩
  · rw [aeval_substitution]
    rcases i with s | u
    · exact stable_subspace_of_commuting_span s
    · simp only [presentation_relation, aeval_rename, Function.comp_assoc]
      rw [← Function.comp_assoc, exists_ad_nilpotent_eigenvector_of_row_pairings]
      exact hR u
  · have hs : ∀ s, v (.inl s) = 0 := by
      intro s
      have h := wed_100 (.inl s) (by simp)
      rw [Fintype.sum_eq_single (Sum.inl s)] at h
      · rw [key] at h
        exact (mul_eq_zero.mp h).resolve_right (h_loc_21585 s)
      · intro l hl
        rw [key]
        simp only [presentation_relation]
        rw [pderiv_auxiliary_of_ne d (n s) s hl]
        simp
    funext i
    rcases i with s | u
    · exact hs s
    · have h := wed_100 (.inr u) (by simp)
      have hd : ∀ l : σ ⊕ ν, pderiv (Sum.inr l) (presentation_relation d r R n f (.inr u)) =
          rename Sum.inr (pderiv l (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u)))) :=
        fun l => pderiv_rename Sum.inr_injective l _
      rw [Fintype.sum_eq_single (Sum.inr u)] at h
      · rw [key, hd] at h
        have h2 : pderiv (Sum.inr u) (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u))) =
            rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (pderiv none (R (f u))) :=
          pderiv_rename (hinj u) none _
        rw [h2, aeval_rename, aeval_rename, exists_ad_nilpotent_eigenvector_of_row_pairings] at h
        exact (mul_eq_zero.mp h).resolve_right (hR' u)
      · intro l hl
        rcases l with s | u'
        · rw [hs s, zero_mul]
        · rw [key, hd, pderiv_eq_zero_of_notMem_vars, map_zero, map_zero, mul_zero]
          intro hmem
          obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
          rcases o with _ | s
          · exact hl (congrArg Sum.inr (Sum.inr_injective ho).symm)
          · exact Sum.inl_ne_inr ho

theorem presentation_bound_of_polynomial_estimate {K : Type} [Field K] [CharZero K] {a g : ℕ} {G : ℕ → ℕ}
    (hE : CoprimeSumHypotheses.valuation_extension_polynomial_estimate a G) (p : σ × Fin d → K) (w : σ ⊕ ν → K) (hcard : card σ + card ν ≤ 2 * a)
    (hg : ∀ i, Bounded_1 g (presentation_relation d r R n f i)) (h1 : 1 ≤ g) (he : polynomial_coordinate_family_condition ∅ (fun i => subst p (presentation_relation d r R n f i)) w)
    (t : σ ⊕ ν) : ∃ P : MvPolynomial ((σ × Fin d) ⊕ Option (Fin 0)) ℤ, Bounded_1 (G g) P ∧ subst p P ≠ 0 ∧
      aeval (Sum.elim p fun o : Option (Fin 0) => o.elim (w t) Fin.elim0) P = 0 := by
  classical
  obtain ⟨P, hPb, hP0, hPe⟩ := hE g K K (σ × Fin d) (σ ⊕ ν) p ∅ (presentation_relation d r R n f) (X (.inr t)) w
    (by rw [Fintype.card_sum]; exact hcard) hg (degree_coeff_bound_variable h1 _) he
  let e : (∅ : Finset (σ ⊕ ν)) → Fin 0 := fun x => (Finset.notMem_empty _ x.2).elim
  have lie_bracket_eq_zero_of_ne : Function.Injective e := fun x => (Finset.notMem_empty _ x.2).elim
  have h_loc_10754 : Function.Injective (Option.map e) := Option.map_injective lie_bracket_eq_zero_of_ne
  have hm : Function.Injective (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) := Sum.map_injective.2 ⟨Function.injective_id, h_loc_10754⟩
  refine ⟨rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) P, bounded_rename_of_le hm hPb, ?_, ?_⟩
  · have hs : ∀ Q : MvPolynomial ((σ × Fin d) ⊕ Option (∅ : Finset (σ ⊕ ν))) ℤ,
        subst p (rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) Q) = rename (Option.map e) (subst p Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [subst]
      | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
      | mul_X F i hF =>
        simp only [subst, map_mul] at hF ⊢
        rw [hF]
        rcases i with k | o <;> simp
    rw [hs]
    intro h0
    exact hP0 (rename_injective _ h_loc_10754 (by rw [h0, map_zero]))
  · rw [aeval_substitution] at hPe
    rw [aeval_rename]
    convert hPe using 3
    funext x
    rcases x with k | _ | ⟨t', ht'⟩
    · rfl
    · simp [subst]
    · simp at ht'

end w_arith.V.number_field_polynomial_2.height_conjecture_reduction
