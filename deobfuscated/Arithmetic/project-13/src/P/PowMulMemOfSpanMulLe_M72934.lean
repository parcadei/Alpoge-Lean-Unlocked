module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M11015

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations

open Classical in
def exists_bounded_eliminant_of_invariant_family (p : Prop) : ℚ := if p then 1 else 0

theorem indicator_of_true {p : Prop} (h : p) : exists_bounded_eliminant_of_invariant_family p = 1 := ite_eq_left h
theorem indicator_of_not {p : Prop} (h : ¬p) : exists_bounded_eliminant_of_invariant_family p = 0 := ite_eq_right h
theorem indicator_ne_zero_iff {p : Prop} : exists_bounded_eliminant_of_invariant_family p ≠ 0 ↔ p := by simp [exists_bounded_eliminant_of_invariant_family]
theorem ite_eq_indicator_mul {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = exists_bounded_eliminant_of_invariant_family p * c := by
  by_cases h : p <;> simp [exists_bounded_eliminant_of_invariant_family, h]
theorem indicator_and (p q : Prop) : exists_bounded_eliminant_of_invariant_family (p ∧ q) = exists_bounded_eliminant_of_invariant_family p * exists_bounded_eliminant_of_invariant_family q := by
  by_cases h : p <;> by_cases h' : q <;> simp [exists_bounded_eliminant_of_invariant_family, h, h']
theorem forall_indicator_eq_prod {J : Type} [Fintype J] (p : J → Prop) : exists_bounded_eliminant_of_invariant_family (∀ j, p j) = ∏ j, exists_bounded_eliminant_of_invariant_family (p j) := by
  classical
  simp only [exists_bounded_eliminant_of_invariant_family, Fintype.prod_boole]
  congr
theorem sum_indicator_eq {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, exists_bounded_eliminant_of_invariant_family (j = a) * f j = f a := by
  classical
  simp [exists_bounded_eliminant_of_invariant_family]
theorem sum_indicator_mul_eq {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, exists_bounded_eliminant_of_invariant_family (a = j) * f j = f a := by
  classical
  simp [exists_bounded_eliminant_of_invariant_family]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → double_block_equiv} {y' : V' → double_block_equiv}

def block_kernel_compatibility (y : V → double_block_equiv) (y' : V' → double_block_equiv) (z : double_block_equiv) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def block_function_submonoid (X : V → Type) (X' : V' → Type) (y : V → double_block_equiv) (y' : V' → double_block_equiv) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, block_kernel_compatibility y y' z K}

theorem block_kernel_compatibility.pow_mul_mem_of_span_mul_le {z : double_block_equiv} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : block_kernel_compatibility y y' z K) : K ∈ block_function_submonoid X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem block_function_mul_mem {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ block_function_submonoid X X' y y') (h' : K' ∈ block_function_submonoid X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ block_function_submonoid X X' y y' := mul_mem h h'

theorem block_function_prod_mem {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ block_function_submonoid X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ block_function_submonoid X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem constant_mem_block_submonoid (c : ℚ) : (fun _ _ => c) ∈ block_function_submonoid X X' y y' :=
  block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun _ _ _ _ _ _ => rfl

theorem block_kernel_compatible_forall {J : Type} [Finite J] (z : J → double_block_equiv) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, block_kernel_compatibility y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => exists_bounded_eliminant_of_invariant_family (P x x')) ∈ block_function_submonoid X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, forall_indicator_eq_prod]
  exact block_function_prod_mem _ fun j _ => block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem local_coordinate_map_compatibility {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ block_function_submonoid X X' y y') {w : W → double_block_equiv} {w' : W' → double_block_equiv}
    (σ : double_block_equiv → double_block_equiv) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ block_function_submonoid Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v wed_100 => hφ v _ _ (wed_100 ▸ h₁)) fun v wed_100 => hφ' v _ _ (wed_100 ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact block_function_mul_mem h h'

theorem transpose_mem_block_submonoid {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ block_function_submonoid X X' y y') :
    (fun x' x => K x x') ∈ block_function_submonoid X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact block_function_mul_mem h h'

theorem exists_compatible_block_kernel {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ block_function_submonoid X X' y y') (Z : Finset double_block_equiv) {z₀ : double_block_equiv}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : double_block_equiv → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, block_kernel_compatibility y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, block_kernel_compatibility y y' z K →
      ∃ A : double_block_equiv → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, block_kernel_compatibility y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases int_109 : z ∈ Z
    · exact single K z int_109 hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v wed_100 => absurd (wed_100 ▸ hy v) int_109) fun v wed_100 => absurd (wed_100 ▸ hy' v) int_109
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem mem_block_submonoid_iff [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ block_function_submonoid X X' y y' ↔ ∃ S : CommonPlacement ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := exists_compatible_block_kernel h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset double_block_equiv), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v wed_100 => h₁ v (Subtype.ext wed_100))
                fun v wed_100 => h₂ v (Subtype.ext wed_100) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact block_function_prod_mem _ fun z _ => block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v wed_100 => h₁ v (wed_100 ▸ S.hp v)) fun v wed_100 => h₂ v (wed_100 ▸ S.hp' v)

theorem exists_common_placement [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : CommonPlacement ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ block_function_submonoid X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, mem_block_submonoid_iff.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := mem_block_submonoid_iff.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem FiniteVariableFamily.siegel_step_of_norm_le {a b : FiniteVariableFamily} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ block_function_submonoid a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card x') :
    a.SiegelGeneratorStep b := by
  obtain ⟨S, h, h'⟩ := (exists_common_placement (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem FiniteVariableFamily.labelled_configuration_relation.local_factor_congruence {a b : FiniteVariableFamily} (h : a.labelled_configuration_relation b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem FiniteVariableFamily.expectation_eq_of_mutual_relation (F : Flat) (G : ℝ) {a b : FiniteVariableFamily} (h : a.labelled_configuration_relation b) (h' : b.labelled_configuration_relation a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.local_factor_congruence hb h0
    simp only [FiniteVariableFamily.ex, h0, hb, ite_true]
  · have hb := h.local_factor_congruence h0
    simp only [FiniteVariableFamily.ex, h0, hb, ite_false, le_antisymm (h.linear_forms_le_twice_bound F h0) (h'.linear_forms_le_twice_bound F hb)]

theorem refl_trans_gen_pi {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end Ari_102.FiniteConfigurations
