import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
namespace NumberFieldPolynomial
open Polynomial NumberField Finset
open Polynomial.Bivariate (swap)
open scoped Classical

variable {L : Type}

def reachable_vertex_lift (mem_succ_of_bounded_iteration : L → Finset L) (CoprimeTripleSequence : Finset L) (x : L) (i : ℕ) : Finset L :=
  Nat.rec (motive := fun _ => Finset L) {x} (fun _ R => R ∪ (R \ CoprimeTripleSequence).biUnion mem_succ_of_bounded_iteration) i

variable (mem_succ_of_bounded_iteration : L → Finset L) (CoprimeTripleSequence : Finset L) (x : L)

theorem reachable_vertex_lift_mono : Monotone (reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem exists_earlier_index (I : ℕ → L → Prop) (m : ℕ) (h0 : I 0 x)
    (hs : ∀ i v v', i < m → I i v → v ∉ CoprimeTripleSequence → v' ∈ mem_succ_of_bounded_iteration v → I (i + 1) v') :
    ∀ i ≤ m, ∀ v ∈ reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x i, ∃ j ≤ i, I j v := by
  intro i
  induction i with
  | zero => intro _ v wed_100; exact ⟨0, le_rfl, by rw [mem_singleton.1 wed_100]; exact h0⟩
  | succ i ih =>
    intro hi v wed_100
    rcases mem_union.1 wed_100 with wed_100 | wed_100
    · obtain ⟨j, hj, h⟩ := ih (by omega) v wed_100
      exact ⟨j, by omega, h⟩
    · obtain ⟨u, hu, wed_100⟩ := mem_biUnion.1 wed_100
      obtain ⟨j, hj, h⟩ := ih (by omega) u (mem_sdiff.1 hu).1
      exact ⟨j + 1, by omega, hs j u v (by omega) h (mem_sdiff.1 hu).2 wed_100⟩

theorem exists_common_denominator_finset (m : ℕ) (hc : (reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x m).card ≤ m) :
    ∃ i < m, reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x (i + 1) = reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x i := by
  by_contra h
  push Not at h
  have : ∀ i ≤ m, i + 1 ≤ (reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x i).card := by
    intro i
    induction i with
    | zero => intro _; simp [reachable_vertex_lift]
    | succ i ih =>
      intro hi
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨reachable_vertex_lift_mono mem_succ_of_bounded_iteration CoprimeTripleSequence x (Nat.le_succ i), (h i (by omega)).symm⟩)
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  have := this m le_rfl
  omega

theorem reachable_iff_refl_trans_gen (i : ℕ) (hs : reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x (i + 1) = reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x i)
    (hB : ∀ v ∈ reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x i, v ∉ CoprimeTripleSequence) (v : L) :
    v ∈ reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence x i ↔ Relation.ReflTransGen (fun a b => b ∈ mem_succ_of_bounded_iteration a) x v := by
  constructor
  · intro wed_100
    obtain ⟨_, _, h⟩ := exists_earlier_index mem_succ_of_bounded_iteration CoprimeTripleSequence x (fun _ v => Relation.ReflTransGen (fun a b => b ∈ mem_succ_of_bounded_iteration a) x v) i .refl
      (fun _ _ _ _ h _ h' => h.tail h') i le_rfl v wed_100
    exact h
  · intro h
    induction h with
    | refl => exact reachable_vertex_lift_mono mem_succ_of_bounded_iteration CoprimeTripleSequence x (Nat.zero_le i) (mem_singleton_self x)
    | tail _ h' ih =>
      rw [← hs]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2 ⟨ih, hB _ ih⟩, h'⟩)

end NumberFieldPolynomial

open NumberFieldPolynomial Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

theorem finite_prime_condition_of_max_valuation_diff : finite_place_discrepancy_triangle_inequality → double_block_equiv → indexed_polynomial_row → finitary_prime_condition := by
  intro of_chordal_distance e2 spe_100 K L _ _ _ _ S EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  obtain ⟨CoprimeTripleSequence, hB, hlo_168⟩ := e2 K L S EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨h_loc_6181, -, -, r₁, r₂, r₁₂, -, -⟩ := hD
  set mem_succ_of_bounded_iteration : L → Finset L := fun v => (homogeneous_system_of_integral_extension O₁ v).biUnion fun y => homogeneous_system_of_integral_extension (swap O₂) y with hnx
  have exists_square_parameter_configuration : SiegelGeneratorStep O₁ O₂ = fun a b => b ∈ mem_succ_of_bounded_iteration a := by
    funext a b; simp [SiegelGeneratorStep, hnx]
  have dist := of_chordal_distance K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hwt : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((dist 0 0 0).1 w hw).le
  have hm := S.P.thr_100
  have hM : 1 ≤ S.P.M := by have := S.P.hM; omega
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have hT : 16 * S.P.m ≤ S.P.T := by
    refine le_trans ?_ S.P.hT
    calc 16 * S.P.m = 16 * 1 * S.P.m ^ 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hs₀ : 1 ≤ S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hE : 1 ≤ S.P.E := le_trans (by have := S.P.hs₁; exact Nat.succ_le_of_lt (by
    have : 0 < S.P.s₁ := by omega
    positivity)) S.P.hE
  have hG : (1 : ℝ) ≤ 12 * S.P.m * S.P.EquivariantPeriodMap := by
    have : 1 ≤ 12 * S.P.m * S.P.EquivariantPeriodMap := Nat.succ_le_of_lt (by unfold HomogeneousEliminationData.EquivariantPeriodMap; positivity)
    exact_mod_cast this
  let I : L → ℕ → L → Prop := fun x i v => (∃ n, n + 2 * i = 2 * S.P.m + 2 ∧ Wro_100 EvenAutomorphicFunctionConditions n v) ∧
    S.P.E * S.A.hh v ≤ (i + 1) * (12 * S.P.m * S.P.EquivariantPeriodMap) * S.U ∧ S.P.s₀ * S.A.hh v ≤ S.U ∧
    S.P.T * S.finite_place_distance τ₁ x v ≤ 2 * i * S.Λ.wt ∧ S.P.T * S.finite_place_distance τ₂ x v ≤ 2 * i * S.Λ.wt
  have hI0 : ∀ x ∈ S.X, I (S.s x) 0 (S.s x) := by
    intro x hx
    have h := (S.val_111 x hx).2.2
    have h0 := S.A.nonneg (S.s x)
    have a : (1 : ℝ) ≤ S.P.s₀ := by exact_mod_cast hs₀
    have b : (1 : ℝ) ≤ S.P.E := by exact_mod_cast hE
    refine ⟨⟨_, rfl, (h_loc_6181.2 x hx).1⟩, ?_, ?_, ?_, ?_⟩
    · have : S.P.E * S.A.hh (S.s x) ≤ S.U := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.E) h0]
      push_cast; nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.s₀) h0]
    · simp [ResidueDerivationData.finite_place_distance, (dist _ 0 0).2.2.2.1 S.P.hD]
    · simp [ResidueDerivationData.finite_place_distance, (dist _ 0 0).2.2.2.1 S.P.hD]
  have h_loc_13634 : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hI : ∀ x ∈ S.X, ∀ i ≤ S.P.m, ∀ v ∈ reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) i, ∃ j ≤ i, I (S.s x) j v := by
    intro x hx
    refine exists_earlier_index mem_succ_of_bounded_iteration CoprimeTripleSequence _ (I (S.s x)) S.P.m (hI0 x hx) ?_
    rintro i v v' hi ⟨⟨n, hn, hd⟩, h₁, -, h₃, h₄⟩ wed_100 hv'
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨y, hy, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨g₁, g₂⟩ := (hlo_168 v wed_100 n hd).2.2 y hy
    obtain ⟨g₂, hd'⟩ := g₂ v' hv'
    obtain ⟨k₁, k₂, k₃, k₄⟩ := spe_100 K L S ρ₁ ρ₂ τ₁ τ₂ v y v' i r₁.1 r₁₂ r₂.2.1 hi.le g₁ g₂ h₁
    have t₁ : S.finite_place_distance τ₁ (S.s x) v' ≤ S.finite_place_distance τ₁ (S.s x) v + S.finite_place_distance τ₁ v v' := (dist _ _ _).2.2.1
    have t₂ : S.finite_place_distance τ₂ (S.s x) v' ≤ S.finite_place_distance τ₂ (S.s x) v + S.finite_place_distance τ₂ v v' := (dist _ _ _).2.2.1
    refine ⟨⟨n, by omega, hd'⟩, ?_, k₂, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₁ h_loc_13634]
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₂ h_loc_13634]
  have mab_100 : ∀ (b : ℝ) (j : ℕ), j ≤ S.P.m → S.P.T * b ≤ 2 * j * S.Λ.wt → 8 * b ≤ S.Λ.wt := by
    intro b j hj h
    have a : (16 : ℝ) * S.P.m ≤ S.P.T := by exact_mod_cast hT
    have a' : (j : ℝ) ≤ S.P.m := by exact_mod_cast hj
    have a'' : (3 : ℝ) ≤ S.P.m := by exact_mod_cast hm
    by_contra hb
    push Not at hb
    nlinarith [mul_le_mul_of_nonneg_right a' hwt, mul_le_mul_of_nonneg_right a hwt]
  refine ⟨CoprimeTripleSequence.biUnion fun b => S.X.filter fun x => b ∈ reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) S.P.m, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ S.P.m fun b _ => ?_).trans ?_
    · rw [← card_image_of_injective _ S.s.injective]
      refine hC (τ₁.u S.s b) _ fun v wed_100 => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 wed_100
      obtain ⟨hx, hb⟩ := mem_filter.1 hx
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl b hb
      exact ⟨(hI0 x hx).2.2.1, mab_100 _ j hj h.2.2.2.1⟩
    · calc _ ≤ 3 * S.P.m * S.P.log_growth_bound_1 * S.P.m := Nat.mul_le_mul_right _ hB
        _ = _ := by unfold HomogeneousEliminationData.fail; ring
  · intro x hx hF
    have hoff : ∀ v ∈ reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) S.P.m, v ∉ CoprimeTripleSequence := fun v wed_100 hb =>
      hF (mem_biUnion.2 ⟨v, hb, mem_filter.2 ⟨hx, wed_100⟩⟩)
    have hcard : (reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) S.P.m).card ≤ S.P.m := by
      refine hC (τ₁.u S.s (S.s x)) _ fun v wed_100 => ?_
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl v wed_100
      refine ⟨h.2.2.1, ?_⟩
      rw [(dist _ _ 0).2.1]
      exact mab_100 _ j hj h.2.2.2.1
    obtain ⟨i, hi, hs⟩ := exists_common_denominator_finset mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) _ hcard
    have hsub := reachable_vertex_lift_mono mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) hi.le
    refine ⟨reachable_vertex_lift mem_succ_of_bounded_iteration CoprimeTripleSequence (S.s x) i, fun v => ?_, (card_le_card hsub).trans hcard, fun v wed_100 => ?_⟩
    · rw [exists_square_parameter_configuration]; exact reachable_iff_refl_trans_gen mem_succ_of_bounded_iteration CoprimeTripleSequence _ i hs (fun v wed_100 => hoff v (hsub wed_100)) v
    · obtain ⟨j, hj, ⟨n, hn, hd⟩, -, -, -, h⟩ := hI x hx i hi.le v wed_100
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have g := hlo_168 v (hoff v (hsub wed_100)) n hd
      refine ⟨g.1, g.2.1, h.trans ?_⟩
      have : (j : ℝ) ≤ S.P.m := by exact_mod_cast (by omega : j ≤ S.P.m)
      gcongr

end NumberFieldPolynomials_1.RationalBoxApproximation
