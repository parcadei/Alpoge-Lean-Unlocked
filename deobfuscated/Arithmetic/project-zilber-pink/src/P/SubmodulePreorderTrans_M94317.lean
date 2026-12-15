module

public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteSetMeasure
open UltrafilterScale FinitePrimeMeasures

variable {R : UltrafilterScale} {σ : Type} [Fintype σ] [DecidableEq σ]

def combine_residue_families (Q : ℕ → ℕ) (T X : prime_residue_family) : prime_residue_family := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem locality_combine_residue_families (Q : ℕ → ℕ) {T X : prime_residue_family} (h_le_7708 : ∀ i, Loc (T i)) (prime_level : ∀ i, Loc (X i))
    (i : ℕ) : Loc (combine_residue_families Q T X i) :=
  ((h_le_7708 i).exi_114 (prime_level i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem mod_eq_combine_residues (Q : ℕ → ℕ) (T X : prime_residue_family) (i ω) :
    X i ω ≡ combine_residue_families Q T X i ω [ZMOD Q i] := by
  simp [combine_residue_families, Int.ModEq]

theorem submodule_property_combine_right {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X₂ X) (T : prime_residue_family) :
    R.SubmodulePreorder Q X₂ (combine_residue_families Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (mod_eq_combine_residues Q T X i ω)), (·.trans (mod_eq_combine_residues Q T X i ω).symm)⟩

theorem residue_relation_combine {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X₂ X) (T : prime_residue_family) :
    R.residue_family_compatible (combine_residue_families Q T X₂) (combine_residue_families Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [combine_residue_families, e.eq]

theorem residue_preorder_refl (Q : ℕ → ℕ) (X : prime_residue_family) : R.SubmodulePreorder Q X X :=
  R.admissible_error_zero.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem inverse_perm_agrees {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X X₂) : R.SubmodulePreorder Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem submodule_preorder_trans {Q : ℕ → ℕ} {X Y Z : prime_residue_family} (h : R.SubmodulePreorder Q X Y) (h' : R.SubmodulePreorder Q Y Z) :
    R.SubmodulePreorder Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem indep_fun_of_factorization {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : characteristic_locus → ℤ}
    {g : characteristic_locus → ι → ℤ} {g' : characteristic_locus → γ} (h : IndepFun f g IntegralFieldRealization) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' IntegralFieldRealization := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem residue_relation_of_independent {τ : Type} [Fintype τ] {X T : prime_residue_family} {x} {V : τ → prime_residue_family} (hX : R.locus_weight_bound X x)
    (hT : R.locus_weight_bound T x) (l : ∀ β i, Loc (V β i)) (h_loc_2253 : R.joint_vs_product_residue_error X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) IntegralFieldRealization)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.locus_weight_bound (combine_residue_families Q T X) x ∧ R.joint_vs_product_residue_error (combine_residue_families Q T X) V := by
  have hd := admissible_error_of_exp_bound (R := R) (hQ.mono fun _ h => h.2)
  have h_le_7708 : ∀ i, Loc (T i) := hT.1 ()
  have prime_level : ∀ i, Loc (X i) := hX.1 ()
  rw [show combine_residue_families Q T X = algebraic_relation_of_cofinite_specializations Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [combine_residue_families, Pi.add_apply, smul_residue_family_apply, algebraic_relation_of_cofinite_specializations]]
  refine residue_family_growth_estimate (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (h_le_7708 i).comp (· / (Q i : ℤ))) (fun i => (prime_level i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.weighted_family_map_1.add hd).add ((paired_frame_of_residue_condition hX h_loc_2253).add hd))).mono'
      (Eventually.of_forall fun _ => measure_weight_nonneg_1 _ _) (hQ.mono fun i h => ?_))
  exact quotient_remainder_weight_bound (h_le_7708 i) (prime_level i) (Ari_102.PrimeLocalAnalysis.Loc.wei_100 fun β => l β i) (x i) h.1 (hi i)

theorem prime_residue_update {A : σ → prime_residue_family} {z} (h : R.prime_residue_bounds A z) (α : σ) {X : prime_residue_family}
    (hX : R.locus_weight_bound X (z α)) (hi : R.joint_vs_product_residue_error X fun β : {β // β ≠ α} => A β) :
    R.prime_residue_bounds (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem prime_residue_of_eventual_bound {A : σ → prime_residue_family} {z} (h : R.prime_residue_bounds A z) (α : σ) {T : prime_residue_family}
    (hT : R.locus_weight_bound T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) IntegralFieldRealization) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.prime_residue_bounds (Function.update A α (combine_residue_families Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := residue_relation_of_independent (h.specialization_add_smul α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.residue_condition_of_avoiding_index α Subtype.val fun β => β.2)
    (fun i => indep_fun_of_factorization (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact prime_residue_update h α hs hn

theorem prime_residue_update_congr {A : σ → prime_residue_family} {z} {α : σ} {X X' : prime_residue_family}
    (h : R.prime_residue_bounds (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.residue_family_compatible X X') :
    R.prime_residue_bounds (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.residue_condition_of_compatible l' (residue_families_compatible_of_pointwise h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using residue_family_compatible.exists_root_reflection_matrix (R := R) (A β)

omit [Fintype σ] in
theorem piecewise_update_outside {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → prime_residue_family)
    (X : prime_residue_family) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem residue_bounds_of_independent_families {A C : σ → prime_residue_family} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.prime_residue_bounds (s.piecewise C A) z) {T : prime_residue_family} (hT : R.locus_weight_bound T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) IntegralFieldRealization) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : prime_residue_family}
    (prime_level : ∀ i, Loc (X i)) (hX : R.SubmodulePreorder Q (A α) X) :
    ∀ s ⊆ insert α t, R.prime_residue_bounds (s.piecewise (Function.update C α (combine_residue_families Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := prime_residue_of_eventual_bound (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => indep_fun_of_factorization (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert prime_residue_update_congr hg (locality_combine_residue_families Q (hT.1 ()) prime_level)
      (residue_relation_combine (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [piecewise_update_outside hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem finite_residue_family_estimate_1 {Z Z₂ : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (h₂ : R.prime_residue_bounds Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.SubmodulePreorder (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → prime_residue_family, (∀ α i, Loc (C α i)) ∧ (∀ α, R.SubmodulePreorder (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.prime_residue_bounds (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.prime_residue_bounds (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => residue_preorder_refl _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, h_le_120, tot_100, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := scaled_box_comparison (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [h_le_120 γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (combine_residue_families (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      residue_bounds_of_independent_families h₁ hT (fun i => indep_fun_of_factorization (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (residue_preorder_refl _ _),
      residue_bounds_of_independent_families h₂' hT (fun i => indep_fun_of_factorization (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (inverse_perm_agrees (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using locality_combine_residue_families (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using h_le_120 β i
    · by_cases hb : β = α
      · subst hb; simpa using submodule_property_combine_right (residue_preorder_refl (R := R) (Q β) (Z β)) T
      · simpa [hb] using tot_100 β

end Ari_102.number_field_zeta_condition.FiniteSetMeasure
