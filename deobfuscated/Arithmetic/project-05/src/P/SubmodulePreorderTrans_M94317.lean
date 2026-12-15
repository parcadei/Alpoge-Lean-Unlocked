module

public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteSetMeasure
open UltrafilterScale FinitePrimeMeasures

variable {R : UltrafilterScale} {σ : Type} [Fintype σ] [DecidableEq σ]

def combine_residue_families (Q : ℕ → ℕ) (T X : prime_residue_family) : prime_residue_family := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem locality_combine_residue_families (Q : ℕ → ℕ) {T X : prime_residue_family} (h_le_7708 : ∀ i, Loc (T i)) (prime_level : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (combine_residue_families Q T X i) :=
  ((h_le_7708 i).exi_114 (prime_level i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem mod_eq_combine_residues (Q : ℕ → ℕ) (T X : prime_residue_family) (i ω) : X i ω ≡ combine_residue_families Q T X i ω [ZMOD Q i] := by
  simp [combine_residue_families, Int.ModEq]

theorem submodule_property_combine_right {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X₂ X) (T : prime_residue_family) : R.SubmodulePreorder Q X₂ (combine_residue_families Q T X) :=
  admissible_error_sequence.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (mod_eq_combine_residues Q T X i ω))

theorem residue_relation_combine {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X₂ X) (T : prime_residue_family) :
    R.residue_family_compatible (combine_residue_families Q T X₂) (combine_residue_families Q T X) :=
  admissible_error_sequence.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem residue_preorder_refl (Q : ℕ → ℕ) (X : prime_residue_family) : R.SubmodulePreorder Q X X := by
  simpa [SubmodulePreorder] using admissible_error_zero

theorem inverse_perm_agrees {Q : ℕ → ℕ} {X X₂ : prime_residue_family} (h : R.SubmodulePreorder Q X X₂) : R.SubmodulePreorder Q X₂ X :=
  admissible_error_sequence.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem submodule_preorder_trans {Q : ℕ → ℕ} {X Y Z : prime_residue_family} (h : R.SubmodulePreorder Q X Y) (h' : R.SubmodulePreorder Q Y Z) : R.SubmodulePreorder Q X Z := by
  refine (admissible_error_sequence.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem indep_fun_of_factorization {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : characteristic_locus → ℤ} {g : characteristic_locus → ι → ℤ} {g' : characteristic_locus → γ}
    (h : IndepFun f g IntegralFieldRealization) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' IntegralFieldRealization := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem residue_relation_of_independent {τ : Type} [Fintype τ] {X T : prime_residue_family} {x} {V : τ → prime_residue_family} (hX : R.locus_weight_bound X x) (hT : R.locus_weight_bound T x)
    (l : ∀ β i, Loc (V β i)) (h_loc_2253 : R.joint_vs_product_residue_error X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) IntegralFieldRealization)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.locus_weight_bound (combine_residue_families Q T X) x ∧ R.joint_vs_product_residue_error (combine_residue_families Q T X) V := by
  have h_le_7708 : ∀ i, Loc (T i) := hT.1 ()
  have prime_level : ∀ i, Loc (X i) := hX.1 ()
  have hj : PairedFrameCondition R X x V := paired_frame_of_residue_condition hX h_loc_2253
  have hn := admissible_error_of_exp_bound (hQ.mono fun _ h => h.2)
  exact residue_family_growth_estimate (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (h_le_7708 i).comp (· / (Q i : ℤ))) (fun i => (prime_level i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (admissible_error_sequence.mono' ((hT.weighted_family_map_1.add hn).add (admissible_error_sequence.add hj hn)) (Eventually.of_forall fun _ => measure_weight_nonneg_1 _ _)
      (hQ.mono fun i hQ => quotient_remainder_weight_bound (h_le_7708 i) (prime_level i) (PrimeLocalAnalysis.Loc.wei_100 fun β => l β i) (x i) hQ.1 (hi i)))

theorem prime_residue_update {A : σ → prime_residue_family} {z} (h : R.prime_residue_bounds A z) (α : σ) {X : prime_residue_family} (hX : R.locus_weight_bound X (z α))
    (hi : R.joint_vs_product_residue_error X fun β : {β // β ≠ α} => A β) : R.prime_residue_bounds (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem prime_residue_of_eventual_bound {A : σ → prime_residue_family} {z} (h : R.prime_residue_bounds A z) (α : σ) {T : prime_residue_family} (hT : R.locus_weight_bound T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) IntegralFieldRealization) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.prime_residue_bounds (Function.update A α (combine_residue_families Q T (A α))) z := by
  have h₃ := residue_relation_of_independent (V := fun β : {β // β ≠ α} => A β) (h.specialization_add_smul α) hT (fun β => h.1 β)
    (h.residue_condition_of_avoiding_index α Subtype.val fun β => β.2)
    (fun i => indep_fun_of_factorization (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact prime_residue_update h α h₃.1 h₃.2

theorem prime_residue_update_congr {A : σ → prime_residue_family} {z} {α : σ} {X X' : prime_residue_family} (h : R.prime_residue_bounds (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.residue_family_compatible X X') : R.prime_residue_bounds (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.residue_condition_of_compatible l' (residue_families_compatible_of_pointwise h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact residue_family_compatible.exists_root_reflection_matrix _

omit [Fintype σ] in
theorem piecewise_update_outside {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → prime_residue_family) (X : prime_residue_family) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem residue_bounds_of_independent_families {A C : σ → prime_residue_family} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.prime_residue_bounds (s.piecewise C A) z) {T : prime_residue_family} (hT : R.locus_weight_bound T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) IntegralFieldRealization) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : prime_residue_family} (prime_level : ∀ i, Loc (X i))
    (hX : R.SubmodulePreorder Q (A α) X) :
    ∀ s ⊆ insert α t, R.prime_residue_bounds (s.piecewise (Function.update C α (combine_residue_families Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases h_loc_19048 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) IntegralFieldRealization := fun i => by
      refine indep_fun_of_factorization (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := prime_residue_of_eventual_bound (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase h_loc_19048, Finset.piecewise_insert, Function.update_self, piecewise_update_outside out]
    exact prime_residue_update_congr one (locality_combine_residue_families Q (hT.1 ()) prime_level) (residue_relation_combine hX T)
  · rw [piecewise_update_outside h_loc_19048]
    exact h s (Finset.erase_eq_of_notMem h_loc_19048 ▸ hs')

theorem finite_residue_family_estimate_1 {Z Z₂ : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (h₂ : R.prime_residue_bounds Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.SubmodulePreorder (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → prime_residue_family, (∀ α i, Loc (C α i)) ∧ (∀ α, R.SubmodulePreorder (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.prime_residue_bounds (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.prime_residue_bounds (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => residue_preorder_refl _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, h_le_120, tot_100, int_109, h_loc_9389⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [h_le_120 β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := scaled_box_comparison l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) IntegralFieldRealization :=
      fun e i => indep_fun_of_factorization (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (combine_residue_families (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      residue_bounds_of_independent_families int_109 hT (ind .inl) (hQ α) (h.1 α) (residue_preorder_refl _ _),
      residue_bounds_of_independent_families h_loc_9389 hT (ind .inr) (hQ α) (h.1 α) (inverse_perm_agrees (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locality_combine_residue_families _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact h_le_120 β
    · rw [hβ, Function.update_self]
      exact submodule_property_combine_right (residue_preorder_refl _ _) T
    · rw [Function.update_of_ne hβ]
      exact tot_100 β

end Ari_102.number_field_zeta_condition.FiniteSetMeasure
