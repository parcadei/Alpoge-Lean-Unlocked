module
public import P.ExistsSurjectiveResidueMap_M51820

@[expose] public section

noncomputable section

open NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (number_field_log_bound)

namespace w_arith.scalar_extension_condition_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section exists_filtered_section_of_degree_zero

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : Type} {e : ζ → A}

private def prime_submodule_bound_1 (p : ℕ) [Fact p.Prime] (e : ζ → A) (γ : ℝ) (r : prime_submodule p A) : Prop :=
  ∃ R ∈ weight_filtration_1 p (fun _ : ζ => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ,
    ∀ y : WittCoordinatePoint p A, r y = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ζ => 2) (fun i => y (e i)) R

private theorem prime_submodule_bound_1.mono {γ γ' : ℝ} {r : prime_submodule p A} (h : prime_submodule_bound_1 p e γ r) (hγ : γ ≤ γ') :
    prime_submodule_bound_1 p e γ' r := by
  obtain ⟨R, hR, hr⟩ := h
  exact ⟨R, mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hR a ha).trans hγ, hr⟩

private theorem prime_submodule_bound_1.mul {γ γ' : ℝ} {r s : prime_submodule p A} (hr : prime_submodule_bound_1 p e γ r) (hs : prime_submodule_bound_1 p e γ' s) :
    prime_submodule_bound_1 p e (γ + γ') (r * s) := by
  obtain ⟨R, hR, hr⟩ := hr
  obtain ⟨S, hS, hs⟩ := hs
  exact ⟨R * S, mul_mem_weight_filtration_add_2 hR hS, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩

private theorem prime_condition_zero_one : prime_submodule_bound_1 p e 0 1 :=
  ⟨1, by simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ζ => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 0)) 0,
    fun y => by simp⟩

private def binary_relation_term_1 (i : ζ) (j : ℕ) (hj : j < 2) : RelationTerm fun _ : ζ => 2 := ⟨(i, j), hj⟩

private theorem witt_coordinate_coeff_bound (i : ζ) {j : ℕ} (hj : j < 2) :
    prime_submodule_bound_1 p e ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2) fun y : WittCoordinatePoint p A => (y (e i)).coeff j := by
  refine ⟨MvPolynomial.X (binary_relation_term_1 i j hj), mem_iff_support_weight_le.2 fun a ha => ?_, fun y => by simp only [ev, aeval_X]; rfl⟩
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul]
    exact le_refl _
  · exact absurd rfl ha

private theorem witt_coefficient_product_bound {Z : Set A} (int_109 : Z ⊆ Set.range e) {j : ℕ} (hj : j < 2) (s : Multiset A)
    (hs : ∀ z ∈ s, z ∈ Z) :
    prime_submodule_bound_1 p e (s.card * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2))
      (s.map fun z => fun y : WittCoordinatePoint p A => (y z).coeff j).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (prime_condition_zero_one : prime_submodule_bound_1 p e 0 1)
  | cons a s ih =>
    obtain ⟨i, rfl⟩ := int_109 (hs _ (Multiset.mem_cons_self _ s))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((witt_coordinate_coeff_bound i hj).mul (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem witt_evaluation_reduction {Z : Set A} (int_109 : Z ⊆ Set.range e) {n : ℕ} {r : prime_submodule p A}
    (hr : r ∈ witt_evaluation_submodule p Z n) : prime_submodule_bound_1 p e (n / p) r := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s, t, hs, ht, hn, rfl⟩ := hr
    have h0 : (⇑(constant_degree_atlas p) : A → prime_submodule p A) = fun z y => (y z).coeff 0 := by
      funext z y
      simp
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hn' : (s.card : ℝ) + p * t.card ≤ n := by exact_mod_cast hn
    rw [h0]
    refine ((witt_coefficient_product_bound int_109 (j := 0) (by norm_num) s hs).mul
      (witt_coefficient_product_bound int_109 (j := 1) (by norm_num) t ht)).mono ?_
    rw [le_div_iff₀ hp]
    calc _ = (s.card : ℝ) + p * t.card := by field_simp; ring
      _ ≤ n := hn'
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR, hr⟩ := hr
    obtain ⟨S, hS, hs⟩ := hs
    exact ⟨R + S, Submodule.add_mem _ hR hS, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
  | smul c r _ hr =>
    obtain ⟨R, hR, hr⟩ := hr
    exact ⟨c • R, Submodule.smul_mem _ c hR, fun y => by rw [Pi.smul_apply, hr, map_smul]⟩

end exists_filtered_section_of_degree_zero

private def lift_of_relations {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : vanishes_on_ideal_1 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) : A →+* S :=
  (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom.liftOfSurjective hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩

private theorem lift_of_relations_apply {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : vanishes_on_ideal_1 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) (l : ι) : lift_of_relations hg x hx (g l) = x l := by
  have h := RingHom.liftOfSurjective_comp_apply (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩ (X l)
  simpa [lift_of_relations] using h

theorem finite_witt_interpolation (h_loc_22416 : padic_number_field_polynomial_condition) {A φ : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Finite φ] {Z : φ → Set A} (int_109 : ∀ f, (Z f).Finite) {β : φ → A} (hβ : ∀ f, IsUnit (β f))
    (h_loc_17562 : prime_coordinate_condition Z β) {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {d : ℕ}
    (hd : ∀ o, finrank ℚ (F o) = d) {J : Ω → ℝ} (t : ∀ o, A →+* F o)
    (ht' : ∀ a : A, ∃ C : ℝ, ∀ o, ht (t o a) ≤ C * max 1 (J o)) (blo_104 : ∀ o, 1 ≤ J o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), number_field_log_bound (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ Z (b w), w (t o z) ≤ 1) → (∀ v, ∀ z ∈ Z (a v), v (t o z) ≤ Real.exp (ρ * J o)) →
      place_selection_height (fun f => t o (β f)) a b < δ * J o := by
  classical
  have : Fintype φ := Fintype.ofFinite φ
  obtain ⟨k, hk⟩ := h_loc_17562
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  let T : Finset A := s ∪ (Set.finite_iUnion int_109).toFinset ∪ Finset.univ.image β ∪ {0}
  have h_loc_23778 : ∀ a ∈ s, a ∈ T := fun a ha => by simp [T, ha]
  have hZT : ∀ f, ∀ a ∈ Z f, a ∈ T := fun f a ha => by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact Or.inl (Or.inl (Or.inr ⟨f, ha⟩))
  have h_mem_2083 : ∀ f, β f ∈ T := fun f => by simp [T]
  have h_loc_18017 : (0 : A) ∈ T := by simp [T]
  have hg : Function.Surjective (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A) := by
    rw [← AlgHom.range_eq_top, aeval_range, eq_top_iff, ← hs]
    exact Algebra.adjoin_mono fun a ha => ⟨⟨a, h_loc_23778 a ha⟩, rfl⟩
  let I : Ideal (MvPolynomial T ℤ) := RingHom.ker (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A)
  have hlift : ∀ {S : Type} [CommRing S] (x : T → S) (hx : vanishes_on_ideal_1 I x) (l : T), lift_of_relations hg x hx l.1 = x l :=
    fun x hx l => lift_of_relations_apply hg x hx l
  let z : φ → T → T := fun f i => if (i : A) ∈ Z f then i else ⟨0, h_loc_18017⟩
  let β' : φ → T := fun f => ⟨β f, h_mem_2083 f⟩
  have h_loc_15803 : polynomial_ideal_relation I z β' k := by
    intro p _ hp x₀ hx₀ _
    obtain ⟨Φ, h_loc_3015, hΦ⟩ := hk p hp (lift_of_relations hg x₀ hx₀)
    choose r hr h_loc_22864 using hΦ
    have hrep : ∀ f, prime_submodule_bound_1 p (fun i => (z f i : A)) (k : ℝ) (r f) := fun f => by
      have h := witt_evaluation_reduction (e := fun i => (z f i : A))
        (fun a ha => ⟨⟨a, hZT f a ha⟩, by simp [z, ha]⟩) (hr f)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
    choose R hR h_loc_15205 using hrep
    have key : ∀ x (hx : vanishes_on_ideal_1 I x) f, padic_coordinate_eval p z β' R x f = Φ (lift_of_relations hg x hx) := by
      intro x hx f
      have e1 : x (β' f) = lift_of_relations hg x hx (β f) := (hlift x hx (β' f)).symm
      have e2 : (fun i => x (z f i)) = fun i => lift_of_relations hg x hx (z f i : A) :=
        funext fun i => (hlift x hx _).symm
      show (x (β' f)).coeff 0 ^ p * ev _ _ (fun i => x (z f i)) (R f) = _
      rw [e1, e2, h_loc_22864 f]
      simp only [Pi.mul_apply, Pi.pow_apply, constant_coordinate_eq_coeff_zero, h_loc_15205 f]
    refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
    rw [key x₀ hx₀ f]
    exact h_loc_3015
  choose ChainMatrixConditions hCf using ht'
  obtain ⟨ρ, hρ, h_loc_17569⟩ := h_loc_22416 T T φ I z β' k h_loc_15803 d δ hδ (∑ l : T, max 0 (ChainMatrixConditions l))
  refine ⟨ρ, hρ, fun o a b h_le_8600 hb ha => ?_⟩
  have h_loc_16021 : 0 ≤ J o := zero_le_one.trans (blo_104 o)
  refine h_loc_17569 (F o) (hd o) (J o) (fun l => t o l) a b h_le_8600 ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := MvPolynomial.comp_aeval_apply (f := (Subtype.val : T → A)) (t o).toIntAlgHom q
    rw [RingHom.mem_ker.1 hq, map_zero] at h
    exact h.symm
  · intro l
    calc ht (t o l) ≤ ChainMatrixConditions l * max 1 (J o) := hCf l o
      _ = ChainMatrixConditions l * J o := by rw [max_eq_right (blo_104 o)]
      _ ≤ max 0 (ChainMatrixConditions l) * J o := mul_le_mul_of_nonneg_right (le_max_right _ _) h_loc_16021
      _ ≤ (∑ l : T, max 0 (ChainMatrixConditions l)) * J o := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : T => max 0 (ChainMatrixConditions l)) (fun _ _ => le_max_left _ _) (Finset.mem_univ l)) h_loc_16021
  · exact fun f => ((hβ f).map (t o)).ne_zero
  · intro w i
    by_cases h : (i : A) ∈ Z (b w)
    · simpa [z, h] using hb w _ h
    · simp [z, h]
  · intro v i
    by_cases h : (i : A) ∈ Z (a v)
    · simpa [z, h] using ha v _ h
    · simpa [z, h] using (Real.exp_pos _).le

end w_arith.scalar_extension_condition_1
