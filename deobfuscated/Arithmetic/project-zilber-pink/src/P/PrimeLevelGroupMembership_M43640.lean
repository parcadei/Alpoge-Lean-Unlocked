import Mathlib
import P.SquareCornerBounds_M61624
import P.SubgroupRelationSymm_M15043
import P.ValuationComparisonConditionHolds_M81667
import P.ValuationNatCastLeOne_M78181
import P.ValuationIntCastLeOne_M82089
import P.MemWtIffAdMulVec_M76645

set_option autoImplicit false

namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)

section h_arg_8201
variable {Γ : Type} [Group Γ]

theorem relative_index_le_card_of_cover (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem finite_and_ncard_le_of_cover {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def subgroup_orbit {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem orbit_card_eq_stabilizer_rel_index {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (subgroup_orbit Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = subgroup_orbit Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, subgroup_orbit, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem card_bound_of_separating_map {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have h_mem_802 : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem h_mem_802
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ h_arg_11156 ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_card_disjoint_orbits {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ eva_108
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h eva_108
    · exact h

end h_arg_8201

section h_arg_9069
open Matrix

theorem inv_prime_pow_le_norm_three {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ level_ne_one)).trans h2

theorem positive_exponent_at_three {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : AffineRelationSystem L (exists_homogeneous_polynomial_over_algebra l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have h_loc_13080 : (scaled_mul_mem_filtration L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(scaled_mul_mem_filtration L ℚ_[3]).det‖ ≤ 1 := by
      rw [h_loc_13080]
      exact Padic.norm_int_le_one _
    have h_loc_17015 : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 h_loc_17015
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have wed_100 : (exists_homogeneous_polynomial_over_algebra 3).ν (((2 * c).factorial : ℚ_[3]) * (scaled_mul_mem_filtration L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (scaled_mul_mem_filtration L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have h_loc_21736 : (1 : ℝ) ≤ (exists_homogeneous_polynomial_over_algebra 3).ν (((2 * c).factorial : ℚ_[3]) * (scaled_mul_mem_filtration L ℚ_[3]).det) := by
        simpa using h1
      exact h_loc_21736.trans wed_100
    norm_num at this
  · exact h0

theorem separating_coordinates_mono_2 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : SeparatingLevelCoordinates v r A) (hr : r ≤ r') : SeparatingLevelCoordinates v r' A := fun i j => (h i j).trans hr

theorem arithmetic_vector_family_mono {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : complex_coordinate_condition n K}
    (h : Ari_100 v r x) (hr : r ≤ r') : Ari_100 v r' x := fun i => (h i).trans hr

theorem arithmetic_family_neg {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : complex_coordinate_condition n K}
    (h : Ari_100 v r x) : Ari_100 v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem arithmetic_family_sub {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : complex_coordinate_condition n K}
    (h : Ari_100 v r x) (h' : Ari_100 v r y) : Ari_100 v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (arithmetic_family_neg h')

theorem separating_coordinates_sub_1 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : SeparatingLevelCoordinates v r A) (h' : SeparatingLevelCoordinates v r B) : SeparatingLevelCoordinates v r (A - B) := fun i => arithmetic_family_sub (h i) (h' i)

theorem arithmetic_family_zero_1 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : Ari_100 v r (0 : complex_coordinate_condition n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem bounded_linear_family_mono_1 {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) r ≤ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨evr_100, blm_100⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, separating_coordinates_mono_2 a2 h⟩, ⟨evr_100, separating_coordinates_mono_2 blm_100 h⟩⟩⟩

theorem product_preservers_mono {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] (h' : complex_coordinate_condition n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) h' r ≤ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨evr_100, blm_100⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨evr_100, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := a2 i x m s p q
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, y2, arithmetic_vector_family_mono h_le_4472 (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := blm_100 i x m s p q
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, y2, arithmetic_vector_family_mono h_le_4472 (mul_le_mul_of_nonneg_right h p)⟩

theorem commuting_matrix_preserves_eigenspace {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] {g : transform_compatible n K} {h : complex_coordinate_condition n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem mul_vec_mem_weight_space_of_fixed {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] {g : transform_compatible n K} (hg : SurjectiveParabolicLieEndomorphism L g) {h : complex_coordinate_condition n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact commuting_matrix_preserves_eigenspace L hc i

theorem preserves_level_of_inverse_bounds {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] (h : complex_coordinate_condition n ℚ_[l]) (r : ℝ)
    (g : rational_transform_condition_1 n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ projection_sum_smul_eq_self h) (ist_101 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 g.1) (ite_101 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (g⁻¹).1) :
    g ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨ist_101, fun i x m s p q => ?_⟩, ⟨ite_101, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, mul_vec_mem_weight_space_of_fixed L h1 f1 i x m, ?_, ?_⟩
    · simpa using ist_101.exi_110 q zero_le_one p
    · rw [sub_self]; exact arithmetic_family_zero_1 (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, mul_vec_mem_weight_space_of_fixed L h2 f2 i x m, ?_, ?_⟩
    · simpa using ite_101.exi_110 q zero_le_one p
    · rw [sub_self]; exact arithmetic_family_zero_1 (by positivity)

theorem mem_commutator_bound_mono {n : ℕ} {K : Type} [Field K] {S T : Set (transform_compatible n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ smooth_mollifier_commutator_deriv_bound S) : g ∈ smooth_mollifier_commutator_deriv_bound T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem mem_pair_of_mem_singletons {n : ℕ} {K : Type} [Field K] {p q : transform_compatible n K} {g : GL (Fin n) K}
    (hp : g ∈ smooth_mollifier_commutator_deriv_bound {p}) (hq : g ∈ smooth_mollifier_commutator_deriv_bound {q}) : g ∈ smooth_mollifier_commutator_deriv_bound {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem prime_level_group_membership {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] {g : rational_transform_condition_1 n l} (hg : g ∈ prime_level_subgroup_1 L l) :
    g ∈ G L ℚ_[l] ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 g.1 ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨evr_100, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, evr_100⟩

theorem mem_group_of_bounded_family {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : rational_transform_condition_1 n l} (hg : g ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}

theorem principal_subgroup_le_compact (d : LocalMatrixAlgebraData L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := positive_exponent_at_three L d.ok.1
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, h_arg_3993⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨bounded_linear_family_mono_1 L ?_ hKr, product_preservers_mono L _ ?_ h_arg_3993⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_prime_pow_le_norm_three _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ level_ne_one (by omega))

theorem bounded_family_le_compact (d : LocalMatrixAlgebraData L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have bounded_relation_complexity_of_section_coordinate : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ level_ne_one hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨bounded_linear_family_mono_1 L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_prime_pow_le_norm_three _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨evr_100, blm_100⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x homogeneous_relation_matrix s p q => ⟨x, homogeneous_relation_matrix, q, ?_⟩⟩, ⟨evr_100, fun i x homogeneous_relation_matrix s p q => ⟨x, homogeneous_relation_matrix, q, ?_⟩⟩⟩
    · have := a2.exi_110 q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact arithmetic_vector_family_mono this (mul_le_mul_of_nonneg_right bounded_relation_complexity_of_section_coordinate p)
    · have := blm_100.exi_110 q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact arithmetic_vector_family_mono this (mul_le_mul_of_nonneg_right bounded_relation_complexity_of_section_coordinate p)

theorem mem_principal_of_congruence (d : LocalMatrixAlgebraData L l c a β B δ w t) (hB : B) (C : ℕ) (k : rational_transform_condition_1 n l) (prime_measure_eq_4 : k ∈ prime_level_subgroup_1 L l)
    (h_cont_126 : k ∈ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}) (h_le_3296 : k ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨h_loc_213, ist_101, ite_101⟩ := prime_level_group_membership L prime_measure_eq_4
  have hd : k ∈ smooth_mollifier_commutator_deriv_bound {δ.1} := mem_commutator_bound_mono (by simp) h_cont_126
  have hw : k ∈ smooth_mollifier_commutator_deriv_bound {w.1} := mem_commutator_bound_mono (by simp) h_cont_126
  obtain ⟨_, exists_norm_reduction, h_le_4175⟩ := d.ww.2.2 k h_loc_213
  obtain ⟨exists_support_pairing, h_arg_10150⟩ := Subgroup.mem_inf.1 (exists_norm_reduction hd)
  have he : k ∈ smooth_mollifier_commutator_deriv_bound {d.e} := h_le_4175 hB (Subgroup.mem_inf.2 ⟨hw, exists_support_pairing⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨h_le_3296, mem_pair_of_mem_singletons he hw⟩, ?_⟩, preserves_level_of_inverse_bounds L _ _ k h_loc_213 exists_support_pairing ist_101 ite_101⟩, preserves_level_of_inverse_bounds L _ _ k h_loc_213 h_arg_10150 ist_101 ite_101⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end h_arg_9069

section h_arg_14419
open Matrix

theorem matrix_ext_of_mul_vec_eq_1 {n : ℕ} {K : Type} [Field K] {A B : transform_compatible n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem ad_sub_2 {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (x y : complex_coordinate_condition n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ad_zero_3 {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] : ad L K (0 : complex_coordinate_condition n K) = 0 := by
  simp [ad]

theorem ad_mul_vec_eq_mul_ad_1 {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) (y : complex_coordinate_condition n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply matrix_ext_of_mul_vec_eq_1
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := finite_scale_index.L.ad_mul_vec_eq_neg_swap (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem disjoint_zero_weight_lower {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] (h : complex_coordinate_condition n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem commute_and_inv_commute_1 {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}

theorem ad_annihilates_first_projector (d : LocalMatrixAlgebraData L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, eval_product_coeff_relation, _, ex, common_divisor_coordinates⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact ad_mul_vec_eq_mul_ad_1 L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← ad_mul_vec_eq_mul_ad_1 L ce, common_divisor_coordinates, ad_zero_3]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, eval_product_coeff_relation, sub_self, mul_zero]
  · rw [← ce, c2]

theorem fix_complement_idempotent (d : LocalMatrixAlgebraData L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply matrix_ext_of_mul_vec_eq_1
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : transform_compatible n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (ad_annihilates_first_projector d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem weight_space_congruence_estimate (d : LocalMatrixAlgebraData L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : transform_compatible n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → Ari_100 (exists_homogeneous_polynomial_over_algebra l) s x →
      ∃ y ∈ lo L d.h' i, Ari_100 (exists_homogeneous_polynomial_over_algebra l) s y ∧ Ari_100 (exists_homogeneous_polynomial_over_algebra l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → Ari_100 (exists_homogeneous_polynomial_over_algebra l) s x →
      ∃ y ∈ lo L d.h' i, Ari_100 (exists_homogeneous_polynomial_over_algebra l) s y ∧ Ari_100 (exists_homogeneous_polynomial_over_algebra l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, h_arg_2087, ce⟩ := ad_annihilates_first_projector d
  have decode_assignment : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) (1 - d.e₁) := separating_coordinates_sub_1 (separating_coordinates_mono_2 separating_identity (one_le_pow₀ level_ne_one)) d.norm_sq_mul_pow_le_sum_of_squares.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := commuting_matrix_preserves_eigenspace L c1 i x hx
  have h_loc_24994 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := decode_assignment.exi_110 hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, h_arg_2077⟩ := hq i _ hx₁ _ (by positivity) h_loc_24994
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ level_ne_one (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have wei_121 : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, h_arg_2087, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (wei_121 _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := commuting_matrix_preserves_eigenspace L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (disjoint_zero_weight_lower L d.h' (by omega : i < 0))) _ (wei_121 x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine arithmetic_family_sub (by simpa using hp1.exi_110 hxs zero_le_one hs) (arithmetic_vector_family_mono h_arg_2077 (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ level_ne_one))
  · rw [sub_sub_cancel]
    refine arithmetic_vector_family_mono h_arg_2077 (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem conjugate_mem_compact_of_prime_level (d : LocalMatrixAlgebraData L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : rational_transform_condition_1 n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ prime_level_subgroup_1 L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨h_loc_3522, ist_101, ite_101⟩ := prime_level_group_membership L h3
  have h_le_4013 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, h_loc_8746⟩ := Subgroup.mem_inf.1 hq
  have h_mem_205 : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h_loc_24669, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 h_loc_24669
    exact mem_group_of_bounded_family L h4
  obtain ⟨⟨_, definable_formula_exists_arrays⟩, ⟨_, eva_104⟩⟩ := (Submonoid.mem_units_iff _ _).1 h_loc_8746
  obtain ⟨h_arg_6073, h_arg_4197⟩ := fix_complement_idempotent d hB
  obtain ⟨h_arg_5870, h_arg_11443⟩ := commute_and_inv_commute_1 L h_mem_205 d.cut.1
  obtain ⟨h_arg_3887, dual_derivation_basis_of_minpoly_frame⟩ := commute_and_inv_commute_1 L h_loc_3522 d.cut.1
  have adjoint_commutator_estimate : ∀ M : transform_compatible n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨ist_101, ?_⟩, ⟨ite_101, ?_⟩⟩⟩
  · refine weight_space_congruence_estimate d C hC q.1 _ h_arg_3887 ?_ ist_101 definable_formula_exists_arrays
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_arg_6073, mul_assoc, adjoint_commutator_estimate _ h_arg_5870, ← mul_assoc, h_arg_4197]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at ite_101 dual_derivation_basis_of_minpoly_frame ⊢
    refine weight_space_congruence_estimate d C hC (q⁻¹).1 _ dual_derivation_basis_of_minpoly_frame ?_ ite_101 eva_104
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_arg_6073, mul_assoc, adjoint_commutator_estimate _ h_arg_11443, ← mul_assoc, h_arg_4197]

end h_arg_14419

section h_arg_2229
open Matrix

theorem weight_space_projector_expansion {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] (x : complex_coordinate_condition n ℚ_[l]) (hx : IntegralMatrixRealization L 2 x)
    (M : transform_compatible n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → transform_compatible n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) B₀ (π i))
    (hlo_118 : 0 ≤ R) (hB0 : 0 ≤ B₀) : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : transform_compatible n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have szp_100 : M = T := matrix_ext_of_mul_vec_eq_1 fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [szp_100]
  intro p q
  show (exists_homogeneous_polynomial_over_algebra l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine log_sum_le_weighted_fibre_sum _ (mul_nonneg hlo_118 hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) hlo_118

theorem inv_mul_vec_eigenvector {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : complex_coordinate_condition n K} {lam : K} (homogeneous_pred : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ homogeneous_pred, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem exists_uniform_inverse_bound (h_arg_6647 : exists_adjoint_weight_projector) (c : ℕ) : ∃ prime_weight_condition_4 : ℕ, ∀ (n : ℕ) (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : rational_transform_condition_1 n l) (d : LocalMatrixAlgebraData L l c a β B δ w t), B → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (2 * a + prime_weight_condition_4 * β)) t := by
  obtain ⟨prime_weight_condition_4, hG⟩ := h_arg_6647 c
  refine ⟨prime_weight_condition_4, fun n L l _ a β B δ w t d hB => ?_⟩
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have nor_101 : 2 ≤ c := by have := d.ok.1.1; omega
  have h_loc_11927 := hG n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : IntegralMatrixRealization L 2 d.x := d.ty.1.conjugate_matrix_action_bound.2.1
  have hxc : IntegralMatrixRealization L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.x := d.norm_sq_mul_pow_le_sum_of_squares.1 d.x (by simp)
  choose π _ h_loc_10901 hπ using fun i : ℤ => h_loc_11927 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ prime_weight_condition_4 := by positivity
  have hlo_118 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + prime_weight_condition_4 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ prime_weight_condition_4 := by
    rw [← pow_mul, ← pow_add, mul_comm β prime_weight_condition_4]
  rw [d.tt.2.1 hB, e2]
  refine ⟨weight_space_projector_expansion L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_loc_10901 hlo_118 hB0,
    weight_space_projector_expansion L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_loc_10901 hlo_118 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ level_ne_one (by push_cast; nlinarith)
  · intro i y hy
    exact inv_mul_vec_eigenvector (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ level_ne_one (by push_cast; nlinarith)

end h_arg_2229

section h_arg_2158
open Matrix

theorem mem_arithmetic_subgroup_of_period_isogeny {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (complex_coordinate_condition n K)} {h : complex_coordinate_condition n K} {r : ℝ} {u : GL (Fin n) K} (hu : PeriodIsogenyData L v c V h r u) : u ∈ arithmetic_matrix_subgroup L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (arithmetic_matrix_subgroup L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem parabolic_automorphism_normalizes_subgroup {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), determinant_product_equations L y g → SurjectiveParabolicLieEndomorphism L k.1 → determinant_product_equations L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : SurjectiveParabolicLieEndomorphism L m.1) : ∀ g ∈ arithmetic_matrix_subgroup L K, m * g * m⁻¹ ∈ arithmetic_matrix_subgroup L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem parabolic_automorphism_of_group_mem {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : SurjectiveParabolicLieEndomorphism L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end h_arg_2158

section h_arg_4671
variable {Γ : Type} [Group Γ]

theorem relative_index_inf_eq (A AnalyticParametrization L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ AnalyticParametrization).relIndex L = AnalyticParametrization.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A AnalyticParametrization L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem absolute_value_locus_congr {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ subgroup_orbit Q y) :
    ∀ w, w ∈ subgroup_orbit Q z ↔ w ∈ subgroup_orbit Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem mem_subgroup_orbit_self {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ subgroup_orbit Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem subgroup_prime_power_window (H prime_level_subgroup_1 integral_matrix_candidates h_loc_17258 P h_arg_12513 : Subgroup Γ) (t : Γ) (Num_100 : Γ → Prop) (R : Γ → Γ → Prop)
    (A finite_encoding_bound mul_pair_matrix_eq_mul_single dedekind_model_condition_3 exists_symplectic_action_with_shift : ℕ) (hA : 0 < A)
    (hHK : H ≤ prime_level_subgroup_1) (h_loc_14008 : P ≤ H) (h_le_3558 : t ∈ integral_matrix_candidates) (hne_109 : h_loc_17258 ≤ prime_level_subgroup_1) (h_le_3522 : h_loc_17258 ≤ integral_matrix_candidates)
    (h_mem_225 : ∀ g ∈ prime_level_subgroup_1, g ∈ integral_matrix_candidates → g ∈ h_loc_17258)
    (h_mem_1416 : ∀ k ∈ P, ∃ m ∈ h_loc_17258, ∃ u, Num_100 u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, Num_100 u → u ∈ h_arg_12513) (hconj : ∀ m ∈ h_loc_17258, ∀ g ∈ h_arg_12513, m * g * m⁻¹ ∈ h_arg_12513)
    (h_loc_16054 : ∀ u, Num_100 u →
      A ≤ finite_encoding_bound * prime_level_subgroup_1.relIndex (integral_matrix_candidates ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (h_loc_17258.map (MulAut.conj t).toMonoidHom).relIndex (integral_matrix_candidates ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ mul_pair_matrix_eq_mul_single)
    (h_arg_13079 : ∀ S : Subgroup Γ, S ≤ integral_matrix_candidates → h_loc_17258.relIndex S ≠ 0 → S.relIndex h_loc_17258 ≠ 0 →
      S.relIndex (h_loc_17258.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_loc_17258.map (MulAut.conj t).toMonoidHom) * h_loc_17258.relIndex S =
        S.relIndex h_loc_17258 * (h_loc_17258.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (determinant_product_equations_of_pos : Finset Γ) (h_le_2642 : determinant_product_equations_of_pos.card ≤ dedekind_model_condition_3) (h_le_1065 : ∀ a ∈ determinant_product_equations_of_pos, a ∈ h_loc_17258) (h_exists_51 : ∀ m ∈ h_loc_17258, ∃ a ∈ determinant_product_equations_of_pos, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ exists_symplectic_action_with_shift ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (commuting_matrix_polynomial_relation : ∀ k ∈ P, ∃ g ∈ h_arg_12513, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ h_loc_17258, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ integral_matrix_candidates, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ h_arg_12513, z⁻¹ * g * k * t ∈ prime_level_subgroup_1) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ h_arg_12513, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ finite_encoding_bound * mul_pair_matrix_eq_mul_single * dedekind_model_condition_3 * exists_symplectic_action_with_shift * S.card := by
  classical
  obtain ⟨S, hSP, h_loc_8169, h_mem_152⟩ := card_bound_of_separating_map (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep exists_symplectic_action_with_shift hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (determinant_product_equations_of_pos ×ˢ Y).image (fun p => p.1 • p.2)
  have h_cont_42 : W.card ≤ dedekind_model_condition_3 * Y.card := by
    calc W.card ≤ (determinant_product_equations_of_pos ×ˢ Y).card := Finset.card_image_le
      _ = determinant_product_equations_of_pos.card * Y.card := Finset.card_product _ _
      _ ≤ dedekind_model_condition_3 * Y.card := Nat.mul_le_mul_right _ h_le_2642
  have h_mem_2450 : ∀ m ∈ h_loc_17258, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := h_exists_51 (m * a) (h_loc_17258.mul_mem hm (h_le_1065 a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := h_exists_51 1 h_loc_17258.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let fin_orthonormal_basis : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ subgroup_orbit h_loc_17258 y)
  have h_mem_2475 : ∀ y ∈ W, (fin_orthonormal_basis y : Set (Γ ⧸ H)) = subgroup_orbit h_loc_17258 y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact h_mem_2450 q hq y hy
  have h_mem_2269 : ∀ y ∈ W, (fin_orthonormal_basis y).card = (MulAction.stabilizer Γ y).relIndex h_loc_17258 := by
    intro y hy
    rw [← orbit_card_eq_stabilizer_rel_index, ← h_mem_2475 y hy, Set.ncard_coe_finset]
  have h_mem_2026 : ∀ y ∈ W, y ∈ fin_orthonormal_basis y ∧ fin_orthonormal_basis y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, mem_subgroup_orbit_self h_loc_17258 y⟩, Finset.filter_subset _ _⟩
  have h_mem_174 : ∀ y z, z ∈ subgroup_orbit h_loc_17258 y → fin_orthonormal_basis z = fin_orthonormal_basis y := by
    intro y z h
    ext w
    simp only [fin_orthonormal_basis, Finset.mem_filter, absolute_value_locus_congr h_loc_17258 h w]
  have h_mem_2012 : ∀ y ∈ W, ∀ y' ∈ W, fin_orthonormal_basis y = fin_orthonormal_basis y' ∨ Disjoint (fin_orthonormal_basis y) (fin_orthonormal_basis y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ fin_orthonormal_basis y ∧ z ∈ fin_orthonormal_basis y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← h_mem_174 y z (Finset.mem_filter.1 h1).2, ← h_mem_174 y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := sum_card_disjoint_orbits W fin_orthonormal_basis h_mem_2026 h_mem_2012
  have hY' : ∀ y ∈ Y, ∃ m ∈ h_loc_17258, ∃ u, Num_100 u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, h_loc_24055⟩ := h_mem_1416 k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 h_loc_24055⟩
  choose! Mf hMf IsUniformizer_1 hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ fin_orthonormal_basis y) → rep (fin_orthonormal_basis y) ∈ Y ∧ rep (fin_orthonormal_basis y) ∈ fin_orthonormal_basis y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have h_exists_119 : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ fin_orthonormal_basis y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, h_loc_17258.inv_mem (h_le_1065 a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * IsUniformizer_1 (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (subgroup_orbit h_loc_17258 (pt o)).Finite then h.toFinset else ∅
  set K₂ := h_loc_17258.map (MulAut.conj t).toMonoidHom with h_arg_7512
  have h_le_8347 : K₂ ≤ integral_matrix_candidates := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact integral_matrix_candidates.mul_mem (integral_matrix_candidates.mul_mem h_le_3558 (h_le_3522 hy)) (integral_matrix_candidates.inv_mem h_le_3558)
  have h_mem_439 : ∀ y ∈ W, (Op (fin_orthonormal_basis y)).card * A ≤ finite_encoding_bound * mul_pair_matrix_eq_mul_single * (fin_orthonormal_basis y).card ∧
      pt (fin_orthonormal_basis y) ∈ subgroup_orbit h_loc_17258 (pt (fin_orthonormal_basis y)) ∧ (Op (fin_orthonormal_basis y) : Set (Γ ⧸ H)) = subgroup_orbit h_loc_17258 (pt (fin_orthonormal_basis y)) := by
    intro y hy
    obtain ⟨h_arg_3533, h_arg_4324⟩ := hrep y hy (h_exists_119 y hy)
    set y₀ := rep (fin_orthonormal_basis y) with hy₀
    set u := IsUniformizer_1 y₀
    have hlo_168 : Num_100 u := hUf y₀ h_arg_3533
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have h_loc_13745 : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ h_arg_3533).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have h_mem_774 : y' ∈ subgroup_orbit h_loc_17258 y := by
      have h1 : y' ∈ subgroup_orbit h_loc_17258 y₀ :=
        ⟨(Mf y₀)⁻¹, h_loc_17258.inv_mem (hMf y₀ h_arg_3533), (congrArg (fun z => (Mf y₀)⁻¹ • z) h_loc_13745).trans (inv_smul_smul _ _)⟩
      exact (absolute_value_locus_congr h_loc_17258 (Finset.mem_filter.1 h_arg_4324).2 y').1 h1
    have h_loc_22481 : (fin_orthonormal_basis y).card = (MulAction.stabilizer Γ y').relIndex h_loc_17258 := by
      rw [h_mem_2269 y hy, ← orbit_card_eq_stabilizer_rel_index, ← orbit_card_eq_stabilizer_rel_index]
      congr 1
      ext w
      exact (absolute_value_locus_congr h_loc_17258 h_mem_774 w).symm
    set S : Subgroup Γ := integral_matrix_candidates ⊓ MulAction.stabilizer Γ y' with h_loc_17124
    have h_loc_8328 : S ≤ integral_matrix_candidates := inf_le_left
    obtain ⟨h_loc_12910, h_loc_5527⟩ := h_loc_16054 u hlo_168
    have spe_100 : prime_level_subgroup_1.relIndex S = h_loc_17258.relIndex S := by
      have e1 : prime_level_subgroup_1 ⊓ S = h_loc_17258 ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨h_mem_225 g h.1 (h_loc_8328 h.2), h.2⟩, fun h => ⟨hne_109 h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right prime_level_subgroup_1 S, ← Subgroup.inf_relIndex_right h_loc_17258 S, e1]
    have hSK : h_loc_17258.relIndex S ≠ 0 := by
      intro h0
      rw [spe_100, h0, mul_zero] at h_loc_12910
      omega
    have h_loc_20812 : S.relIndex h_loc_17258 ≠ 0 := by
      rw [relative_index_inf_eq integral_matrix_candidates _ h_loc_17258 h_le_3522, ← h_loc_22481]
      exact Finset.card_ne_zero.2 ⟨y, (h_mem_2026 y hy).1⟩
    obtain ⟨hm1, par_101⟩ := h_arg_13079 S h_loc_8328 hSK h_loc_20812
    have exists_ad_nilpotent_eigenvector_of_row_pairings : pt (fin_orthonormal_basis y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (fin_orthonormal_basis y))).relIndex h_loc_17258 = S.relIndex K₂ := by
      have local_valuation_transfer_of_variable_family : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [exists_ad_nilpotent_eigenvector_of_row_pairings, MulAction.stabilizer_smul_eq_stabilizer_map_conj, h_loc_17124, relative_index_inf_eq integral_matrix_candidates _ K₂ h_le_8347,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ h_loc_17258 (MulAut.conj t).injective, Subgroup.map_map, local_valuation_transfer_of_variable_family,
        Subgroup.map_id]
    have hfin : (subgroup_orbit h_loc_17258 (pt (fin_orthonormal_basis y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [orbit_card_eq_stabilizer_rel_index, hstab]
      exact hm1
    have h_loc_3550 : (Op (fin_orthonormal_basis y) : Set (Γ ⧸ H)) = subgroup_orbit h_loc_17258 (pt (fin_orthonormal_basis y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have h_loc_13897 : (Op (fin_orthonormal_basis y)).card = S.relIndex K₂ := by
      rw [← hstab, ← orbit_card_eq_stabilizer_rel_index, ← h_loc_3550, Set.ncard_coe_finset]
    refine ⟨?_, mem_subgroup_orbit_self h_loc_17258 _, h_loc_3550⟩
    rw [h_loc_13897, h_loc_22481, ← relative_index_inf_eq integral_matrix_candidates _ h_loc_17258 h_le_3522]
    have submodule_independence : K₂.relIndex S ≤ mul_pair_matrix_eq_mul_single := h_loc_5527
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (finite_encoding_bound * h_loc_17258.relIndex S) := by
          rw [← spe_100]; exact Nat.mul_le_mul_left _ h_loc_12910
      _ = finite_encoding_bound * (S.relIndex K₂ * h_loc_17258.relIndex S) := by ring
      _ = finite_encoding_bound * (S.relIndex h_loc_17258 * K₂.relIndex S) := by rw [par_101]
      _ ≤ finite_encoding_bound * (S.relIndex h_loc_17258 * mul_pair_matrix_eq_mul_single) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ submodule_independence)
      _ = finite_encoding_bound * mul_pair_matrix_eq_mul_single * S.relIndex h_loc_17258 := by ring
  let V : Finset (Γ ⧸ H) := (W.image fin_orthonormal_basis).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', h_loc_22284⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨fin_orthonormal_basis y, ho', ?_⟩
    have hO := (h_mem_439 y hy).2.2
    have h1 : o ∈ subgroup_orbit h_loc_17258 (pt (fin_orthonormal_basis y)) := by rw [← hO]; exact h_loc_22284
    have h2 : k • o ∈ subgroup_orbit h_loc_17258 (pt (fin_orthonormal_basis y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, h_loc_17258.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have h_loc_7960 : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y h_loc_7960
    obtain ⟨h_arg_3533, h_arg_4324⟩ := hrep y hy (h_exists_119 y hy)
    set y₀ := rep (fin_orthonormal_basis y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 h_arg_4324).2
    have hM := hMf y₀ h_arg_3533
    have hU := hUf y₀ h_arg_3533
    have h_loc_19538 := hMU y₀ h_arg_3533
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ h_loc_17258 := h_loc_17258.mul_mem (h_loc_17258.inv_mem ha) hM
    have prime_condition_of_integral_matrix : ((k * t : Γ) : Γ ⧸ H) = ((m * IsUniformizer_1 y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * IsUniformizer_1 y₀ * t : Γ) : Γ ⧸ H) := by rw [h_loc_19538]
        _ = ((m * IsUniformizer_1 y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * IsUniformizer_1 y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 prime_condition_of_integral_matrix.symm
    refine ⟨m * t, integral_matrix_candidates.mul_mem (h_le_3522 hm) h_le_3558, ?_, m * (IsUniformizer_1 y₀)⁻¹ * m⁻¹, hconj m hm _ (h_arg_12513.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨fin_orthonormal_basis y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (h_mem_439 y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (fin_orthonormal_basis y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * IsUniformizer_1 y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * IsUniformizer_1 y₀ * t) = ((m * IsUniformizer_1 y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (h_mem_439 y hy).2.1
    · have : (m * t)⁻¹ * (m * (IsUniformizer_1 y₀)⁻¹ * m⁻¹) * k * t = (m * IsUniformizer_1 y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, commuting_matrix_polynomial_relation k (hSP k hk), fun k' hk' hr => h_loc_8169 k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image fin_orthonormal_basis, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image fin_orthonormal_basis, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image fin_orthonormal_basis, finite_encoding_bound * mul_pair_matrix_eq_mul_single * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (h_mem_439 y hy).1
      _ = finite_encoding_bound * mul_pair_matrix_eq_mul_single * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ finite_encoding_bound * mul_pair_matrix_eq_mul_single * (dedekind_model_condition_3 * Y.card) := Nat.mul_le_mul_left _ h_cont_42
      _ ≤ finite_encoding_bound * mul_pair_matrix_eq_mul_single * (dedekind_model_condition_3 * (exists_symplectic_action_with_shift * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mem_152)
      _ = finite_encoding_bound * mul_pair_matrix_eq_mul_single * dedekind_model_condition_3 * exists_symplectic_action_with_shift * S.card := by ring

end h_arg_4671

section h_arg_1543
variable {Γ : Type} [Group Γ]

theorem map_conjugation_subgroup (integral_matrix_candidates h_loc_17258 : Subgroup Γ) (hne_109 : h_loc_17258 ≤ integral_matrix_candidates) (z : integral_matrix_candidates) :
    (h_loc_17258.subgroupOf integral_matrix_candidates).map (MulAut.conj z).toMonoidHom =
      (h_loc_17258.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf integral_matrix_candidates := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, hne_109 hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem conjugate_subgroup_le_integral_matrices (integral_matrix_candidates h_loc_17258 : Subgroup Γ) (hne_109 : h_loc_17258 ≤ integral_matrix_candidates) {z : Γ} (hz : z ∈ integral_matrix_candidates) :
    h_loc_17258.map (MulAut.conj z).toMonoidHom ≤ integral_matrix_candidates := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact integral_matrix_candidates.mul_mem (integral_matrix_candidates.mul_mem hz (hne_109 hy)) (integral_matrix_candidates.inv_mem hz)

theorem subgroup_commutation_reduction (hM : conjugate_rel_index_product_formula) (integral_matrix_candidates h_loc_17258 S : Subgroup Γ) (t s : Γ) (h_le_3558 : t ∈ integral_matrix_candidates) (h_ne_zero_1119 : s ∈ integral_matrix_candidates)
    (hst : s * t * s⁻¹ = t⁻¹) (hne_109 : h_loc_17258 ≤ integral_matrix_candidates) (h_loc_8328 : S ≤ integral_matrix_candidates)
    (hcomm : ∀ z ∈ integral_matrix_candidates, h_loc_17258.relIndex (h_loc_17258.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : h_loc_17258.relIndex S ≠ 0) (h2 : S.relIndex h_loc_17258 ≠ 0) :
    S.relIndex (h_loc_17258.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_loc_17258.map (MulAut.conj t).toMonoidHom) * h_loc_17258.relIndex S =
        S.relIndex h_loc_17258 * (h_loc_17258.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := map_conjugation_subgroup integral_matrix_candidates h_loc_17258 hne_109
  have hw : (⟨s, h_ne_zero_1119⟩ : integral_matrix_candidates) * ⟨t, h_le_3558⟩ * (⟨s, h_ne_zero_1119⟩ : integral_matrix_candidates)⁻¹ = (⟨t, h_le_3558⟩ : integral_matrix_candidates)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : integral_matrix_candidates, (h_loc_17258.subgroupOf integral_matrix_candidates).relIndex ((h_loc_17258.subgroupOf integral_matrix_candidates).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (conjugate_subgroup_le_integral_matrices integral_matrix_candidates h_loc_17258 hne_109 z.2)]
    exact hcomm z z.2
  have h_loc_21736 : (h_loc_17258.subgroupOf integral_matrix_candidates).relIndex (S.subgroupOf integral_matrix_candidates) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf h_loc_8328]; exact h1
  have h2' : (S.subgroupOf integral_matrix_candidates).relIndex (h_loc_17258.subgroupOf integral_matrix_candidates) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hne_109]; exact h2
  obtain ⟨a1, a2⟩ := hM integral_matrix_candidates (h_loc_17258.subgroupOf integral_matrix_candidates) (S.subgroupOf integral_matrix_candidates) ⟨t, h_le_3558⟩ ⟨s, h_ne_zero_1119⟩ hw hc h_loc_21736 h2'
  have hle : h_loc_17258.map (MulAut.conj t).toMonoidHom ≤ integral_matrix_candidates := conjugate_subgroup_le_integral_matrices integral_matrix_candidates h_loc_17258 hne_109 h_le_3558
  rw [tr ⟨t, h_le_3558⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf h_loc_8328, Subgroup.relIndex_subgroupOf hne_109,
    Subgroup.relIndex_subgroupOf h_loc_8328] at a2
  exact ⟨a1, a2⟩

end h_arg_1543

section h_arg_12740
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem exists_prime_level_cover (hC : count_of_invariant_set_family) (L : IntegralLieBracket n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (rational_transform_condition_1 n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ prime_level_subgroup_1 L l := by
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, bounded_linear_family_mono_1 L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact inv_prime_pow_le_norm_three j hj

theorem exists_prime_power_inverse_bound (z : rational_transform_condition_1 n l) : ∃ N : ℕ, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have level_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R level_ne_one
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem normalized_inverse_data_inv {b : ℝ} {z : rational_transform_condition_1 n l} (h : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) b z) : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem conjugate_inverse_bound {N : ℕ} {z k : rational_transform_condition_1 n l} (hz : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ N) z) (val_151 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 k.1)
    (valuation_condition_of_analytic_hypotheses : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (k⁻¹).1) : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul val_151 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul valuation_condition_of_analytic_hypotheses (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem normalized_inverse_data_mono {b b' : ℝ} {z : rational_transform_condition_1 n l} (h : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) b z) (hb : b ≤ b') : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) b' z :=
  ⟨separating_coordinates_mono_2 h.1 hb, separating_coordinates_mono_2 h.2 hb⟩

end h_arg_12740

section h_arg_13987
open Matrix

theorem interfield_of_extension_conditions (h_arg_13651 : polynomial_method_hypothesis) (h_arg_7504 : polynomial_scalar_condition) (h_arg_9108 : scaled_polynomial_hypothesis) (admissible_group_condition : stabilizer_index_and_conjugate_bounds) (h_arg_710 : conjugate_rel_index_product_formula) (h_arg_11881 : count_of_invariant_set_family)
    (h_arg_4109 : polynomial_methods_intermediate_field_condition) (h_arg_6647 : exists_adjoint_weight_projector) : local_subgroup_index_comparison_condition := by
  intro c
  obtain ⟨lie_filtration_condition, hD⟩ := h_arg_13651 c
  obtain ⟨differential_continuity_condition_35, hT⟩ := h_arg_7504 c
  obtain ⟨complex_matrix_function_condition, hM⟩ := h_arg_9108 c
  obtain ⟨coordinate_sublattice_2, hS⟩ := admissible_group_condition c
  obtain ⟨extend_local_section, hE⟩ := h_arg_4109 c
  obtain ⟨prime_weight_condition_4, hG⟩ := exists_uniform_inverse_bound h_arg_6647 c
  refine ⟨max (max lie_filtration_condition differential_continuity_condition_35) (max (max complex_matrix_function_condition coordinate_sublattice_2) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, h_le_3236⟩, ⟨h_loc_15807, hCS⟩, integral_finset⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨h_arg_10023, hT'⟩ := hT C h_le_3236
  obtain ⟨h_arg_14041, hM'⟩ := hM C h_loc_15807
  obtain ⟨h_arg_14809, hS'⟩ := hS C hCS
  refine ⟨prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have mul_map_div_of_fixed : l.Prime := Fact.out
  have h_loc_9606 : 0 < l := mul_map_div_of_fixed.pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast mul_map_div_of_fixed.one_lt.le
  have hβ := positive_exponent_at_three L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_loc_17258 := prime_level_subgroup_1 L l ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} with h_arg_12492
  set integral_matrix_candidates := G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} with h_arg_7375
  have h_le_3558 : t ∈ integral_matrix_candidates := d.tt.1
  have h_le_4013 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_le_3558).1
  obtain ⟨h_mem_1957, s, h_ne_zero_1119, hst⟩ := hT' n L l a β B δ w t d hB
  have double_block_equiv_1 := (hE n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.ok.1).2.1
  have denominator_mul_height_le_prod := hG n L l a β B δ w t d hB
  have h_le_3522 : h_loc_17258 ≤ integral_matrix_candidates := fun g hg =>
    Subgroup.mem_inf.2 ⟨(prime_level_group_membership L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_le_7704 : h_loc_17258 ≤ prime_level_subgroup_1 L l := inf_le_left
  have h_mem_225 : ∀ g ∈ prime_level_subgroup_1 L l, g ∈ integral_matrix_candidates → g ∈ h_loc_17258 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have h_loc_6236 := principal_subgroup_le_compact d C integral_finset
  have h_le_2657 : d.P C ≤ prime_level_subgroup_1 L l := h_loc_6236.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (prime_level_group_membership L (h_le_2657 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ smooth_mollifier_commutator_deriv_bound {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact mem_commutator_bound_mono (by simp) h5
  have h_loc_23231 : ∀ x y z : rational_transform_condition_1 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ integral_matrix_candidates, h_loc_17258.relIndex (h_loc_17258.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := exists_prime_power_inverse_bound z
    obtain ⟨s', _, hs'⟩ := exists_prime_level_cover h_arg_11881 L (2 * N) β hβ
    refine (relative_index_le_card_of_cover h_loc_17258 (prime_level_subgroup_1 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_loc_213, ist_101, ite_101⟩ := prime_level_group_membership L (h_le_7704 hk)
      have h_loc_9730 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_loc_23231 _ _ _ h_loc_9730 h_loc_213 ((G L ℚ_[l]).inv_mem h_loc_9730)) (conjugate_inverse_bound hN ist_101 ite_101)
    · intro g hg g' hg' h3
      have hle := conjugate_subgroup_le_integral_matrices integral_matrix_candidates h_loc_17258 h_le_3522 hz
      exact h_mem_225 _ h3 (integral_matrix_candidates.mul_mem (integral_matrix_candidates.inv_mem (hle hg)) (hle hg'))
  have hlo_102 := conjugate_mem_compact_of_prime_level d hB C integral_finset
  obtain ⟨sY, _, hsY⟩ := exists_prime_level_cover h_arg_11881 L (2 * (2 * a + prime_weight_condition_4 * β)) β hβ
  have h_le_3095 : {y : rational_transform_condition_1 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') = y}.Finite := by
    refine (finite_and_ncard_le_of_cover _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ prime_level_subgroup_1 L l then
      ((h.choose * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') else ((1 : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_loc_213, ist_101, ite_101⟩ := prime_level_group_membership L (h_le_2657 hk)
    have hb : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (2 * (2 * a + prime_weight_condition_4 * β))) (t⁻¹ * k * t) := by
      have := conjugate_inverse_bound (normalized_inverse_data_inv denominator_mul_height_le_prod) ist_101 ite_101
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_le_4013) h_loc_213 h_le_4013) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ prime_level_subgroup_1 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨matrix_comparison_of_local_data, h_le_6153⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hlo_102 _ ((d.P C).mul_mem ((d.P C).inv_mem matrix_comparison_of_local_data) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (prime_level_subgroup_1 L l).mul_mem ((prime_level_subgroup_1 L l).inv_mem h_le_6153) h3
  obtain ⟨s0, h_loc_4233, hs0⟩ := h_arg_11881 n L l 0 (C * β)
  let lie_bracket_matrix_intertwine : rational_transform_condition_1 n l → rational_transform_condition_1 n l := fun a' =>
    if h : ∃ m ∈ h_loc_17258, a'⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let determinant_product_equations_of_pos := (s0.filter (fun a' => ∃ m ∈ h_loc_17258, a'⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹)).image lie_bracket_matrix_intertwine
  have h_le_2642 : determinant_product_equations_of_pos.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h_loc_4233
  have h_le_1065 : ∀ a' ∈ determinant_product_equations_of_pos, a' ∈ h_loc_17258 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [lie_bracket_matrix_intertwine, dif_pos hb']
    exact hb'.choose_spec.1
  have h_exists_51 : ∀ m ∈ h_loc_17258, ∃ a' ∈ determinant_product_equations_of_pos, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨h_le_6811, ist_101, ite_101⟩ := prime_level_group_membership L (h_le_7704 hm)
    obtain ⟨b, hb, dedekind_bound_of_eliminant⟩ := hs0 m h_le_6811 ⟨by simpa using ist_101, by simpa using ite_101⟩
    have hex : ∃ m ∈ h_loc_17258, b⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, dedekind_bound_of_eliminant⟩
    refine ⟨lie_bracket_matrix_intertwine b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [lie_bracket_matrix_intertwine, dif_pos hex]
    obtain ⟨hm0, h_arg_3845⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_loc_17258 := h_loc_17258.mul_mem (h_loc_17258.inv_mem hm0) hm
    have h_le_3296 : hex.choose⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) _).mul_mem ((bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) _).inv_mem h_arg_3845) dedekind_bound_of_eliminant
    exact mem_principal_of_congruence d hB C _ (h_le_7704 hmem) (Subgroup.mem_inf.1 hmem).2 h_le_3296
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (rational_transform_condition_1 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l) →
        ((k * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, h_arg_11869, hs1⟩ := exists_prime_level_cover h_arg_11881 L (h_arg_14041 * β) β hβ
    let F : rational_transform_condition_1 n l → rational_transform_condition_1 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ prime_level_subgroup_1 L l then
        ((h.choose * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') else ((1 : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans h_arg_11869, ?_⟩
    rintro k hk ⟨g, hg, has_independent_restrictions, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have h_loc_13637 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_loc_13637) hg h_loc_13637
    have h_loc_18139 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : rational_transform_condition_1 n l) : transform_compatible n ℚ_[l]), has_independent_restrictions,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_loc_24669 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ prime_level_subgroup_1 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have noe_100 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' h_loc_18139 h_loc_24669
    have h_loc_3522 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_le_4013) (hPG _ hq) h_le_4013
    obtain ⟨a', ha', h4⟩ := hs1 _ h_loc_3522 noe_100
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ prime_level_subgroup_1 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨matrix_comparison_of_local_data, hlo_139⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hlo_102 _ ((d.P C).mul_mem ((d.P C).inv_mem matrix_comparison_of_local_data) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (prime_level_subgroup_1 L l).mul_mem ((prime_level_subgroup_1 L l).inv_mem hlo_139) h4
  have h_loc_16054 : ∀ u, PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (h_arg_14809 * β) * (prime_level_subgroup_1 L l).relIndex (integral_matrix_candidates ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) ((u * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) ∧
      (h_loc_17258.map (MulAut.conj t).toMonoidHom).relIndex
        (integral_matrix_candidates ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) ((u * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) ≤ l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨scalar_tower_submodule_bound, differential_mem_sup⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨scalar_tower_submodule_bound, ?_⟩
    obtain ⟨s2, h_arg_11321, det_eq_weight_two_minor⟩ := exists_prime_level_cover h_arg_11881 L (h_arg_14809 * β) β hβ
    refine ((relative_index_le_card_of_cover (h_loc_17258.map (MulAut.conj t).toMonoidHom) ((prime_level_subgroup_1 L l).map (MulAut.conj t).toMonoidHom)
      (integral_matrix_candidates ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) ((u * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans h_arg_11321)
    · intro g hg
      have h_lt_599 : g ∈ integral_matrix_candidates := (Subgroup.mem_inf.1 hg).1
      have h_le_7478 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_lt_599).1
      obtain ⟨a', ha', h4⟩ := det_eq_weight_two_minor _ (h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_le_4013) h_le_7478 h_le_4013) (differential_mem_sup g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_lt_130⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_lt_130
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_lt_130]; group
      have h_loc_19227 : k ∈ integral_matrix_candidates := by
        rw [hk']
        exact integral_matrix_candidates.mul_mem (integral_matrix_candidates.mul_mem (integral_matrix_candidates.inv_mem h_le_3558)
          (integral_matrix_candidates.mul_mem (integral_matrix_candidates.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) h_le_3558
      refine Subgroup.mem_map.2 ⟨k, h_mem_225 k hk h_loc_19227, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_lt_130
  have commuting_matrix_polynomial_relation : ∀ k ∈ d.P C, ∃ g ∈ arithmetic_matrix_subgroup L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (arithmetic_matrix_subgroup L ℚ_[l]).mul_mem h_mem_1957
      (parabolic_automorphism_normalizes_subgroup L double_block_equiv_1 k (parabolic_automorphism_of_group_mem L (hPG k hk)) _ ((arithmetic_matrix_subgroup L ℚ_[l]).inv_mem h_mem_1957)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact h_loc_6236 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ prime_level_subgroup_1 L l := by
    rintro k _ k' _ ⟨g, hg, has_independent_restrictions, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [has_independent_restrictions]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (prime_level_subgroup_1 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') = ((k' * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, analytic_condition_12, h_loc_20465⟩ := subgroup_prime_power_window d.K' (prime_level_subgroup_1 L l) integral_matrix_candidates h_loc_17258 (d.P C) (arithmetic_matrix_subgroup L ℚ_[l]) t
    (fun u => PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l)
    (l ^ a) (l ^ (h_arg_14809 * β)) (l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2))
    (pow_pos h_loc_9606 a) inf_le_left h_loc_6236 h_le_3558 h_le_7704 h_le_3522 h_mem_225
    (hD' n L l a β B δ w t d)
    (fun u hu => mem_arithmetic_subgroup_of_period_isogeny L (exists_homogeneous_polynomial_over_algebra l) hu)
    (fun m hm g hg => parabolic_automorphism_normalizes_subgroup L double_block_equiv_1 m (parabolic_automorphism_of_group_mem L (prime_level_group_membership L (h_le_7704 hm)).1) g hg)
    h_loc_16054
    (fun S' h_arg_5329 h1 h2 => subgroup_commutation_reduction h_arg_710 integral_matrix_candidates h_loc_17258 S' t s h_le_3558 h_ne_zero_1119 hst h_le_3522 h_arg_5329 hcomm h1 h2)
    h_le_3095.toFinset (fun y => h_le_3095.mem_toFinset)
    determinant_product_equations_of_pos h_le_2642 h_le_1065 h_exists_51
    hrefl hsymm hsep hN1 commuting_matrix_polynomial_relation
  have h_le_7729 : prime_weight_condition_4 ≤ prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, h_le_2657, bounded_family_le_compact d _ (by omega), h_le_4013,
    normalized_inverse_data_mono denominator_mul_height_le_prod (pow_le_pow_right₀ level_ne_one (Nat.add_le_add_left (Nat.mul_le_mul h_le_7729 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(analytic_condition_12 k hk).1, (analytic_condition_12 k hk).2.1,
      fun k' hk' g hg has_independent_restrictions h3 => (analytic_condition_12 k hk).2.2 k' hk' ⟨g, hg, has_independent_restrictions, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (h_arg_14809 * β) + β) * n ^ 2 ≤ (2 * h_arg_14809 + 1) * c ^ 2 * β := by
    calc (2 * (h_arg_14809 * β) + β) * n ^ 2 = ((2 * h_arg_14809 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_arg_14809 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_arg_14809 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_arg_14041 * β) + β) * n ^ 2 ≤ (2 * h_arg_14041 + 1) * c ^ 2 * β := by
    calc (2 * (h_arg_14041 * β) + β) * n ^ 2 = ((2 * h_arg_14041 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_arg_14041 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_arg_14041 + 1) * c ^ 2 * β := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : h_arg_14809 * β + (2 * (h_arg_14809 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_arg_14041 * β) + β) * n ^ 2 ≤
      (prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2) * β := by
    have e : (prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2) * β =
        prime_weight_condition_4 * β + (h_arg_14809 * β + (2 * h_arg_14809 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_arg_14041 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have ten_101 : l ^ (h_arg_14809 * β) * l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2) ≤
      l ^ ((prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_loc_9606 parabolic_lie_automorphism_exp_of_nilpotent_ad
  calc V.card * l ^ a ≤ l ^ (h_arg_14809 * β) * l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2) * S.card := h_loc_20465
    _ ≤ _ := Nat.mul_le_mul_right _ ten_101

end h_arg_13987

theorem interfield_of_polynomial_extension (h_arg_13651 : polynomial_method_hypothesis) (h_arg_9108 : scaled_polynomial_hypothesis) (admissible_group_condition : stabilizer_index_and_conjugate_bounds) : local_subgroup_index_comparison_condition :=
  interfield_of_extension_conditions h_arg_13651 (intermediate_field_of_quadratic_bound determinant_product_equations_of_nilpotent_ad) h_arg_9108 admissible_group_condition group_action_property valuation_comparison_condition_holds_1 determinant_product_equations_of_nilpotent_ad number_field_extension_condition_holds_7

end finite_scale_index.finitary_prime_condition
