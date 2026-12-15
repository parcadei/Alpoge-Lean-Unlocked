module

public import P.NegApplyNegLe_M96956

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

open Algebra

variable {M : Type*} [AddCommMonoid M]

def Bou_100 (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem Bou_100.exists_root_reflection_matrix (q : M → ℝ) (a : M) : Bou_100 q a a 0 := fun u => by simp

theorem Bou_100.add (h : Bou_100 q a b c) (h' : Bou_100 q a' b' c') : Bou_100 q (a + a') (b + b') (c + c') := fun u => by
  have h₁ := h (a' + u)
  have h₂ := h' (b + u)
  rw [add_left_comm a', add_left_comm b'] at h₂
  rw [add_assoc, add_assoc]
  linarith

theorem Bou_100.comparison_add_left (h : Bou_100 q a b c) (z : M) : Bou_100 q (z + a) (z + b) c := by
  simpa using (Bou_100.exists_root_reflection_matrix q z).add h

theorem grothendieck_of_eq_iff : GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists (x := a) (y := b)).trans (by simp)

theorem exists_extension_with_degree (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj ξ
  exact ⟨a, b, h⟩

theorem local_quantity_le (h_le_8751 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ} (hw : ∀ u, q u + r ≤ q (w + u))
    (h : Bou_100 q (a + w) w c) : q a ≤ c := by
  have iter : ∀ n : ℕ, q (w + n • a) ≤ q w + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n • a)
      rw [succ_nsmul', ← add_assoc, add_comm w a]
      push_cast
      linarith
  have pow : ∀ k : ℕ, 2 ^ k * q a ≤ q (2 ^ k • a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h_le_8751 (2 ^ k • a)
      rw [pow_succ' 2 k, pow_succ' 2 k, mul_smul, two_smul]
      linarith
  by_contra hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have h₁ := iter (2 ^ k)
  push_cast at h₁
  linarith [pow k, hw (2 ^ k • a)]

theorem exists_subadditive_group_function (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_le_8751 : ∀ a, 2 * q a ≤ q (a + a))
    (hei_109 : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, group_function_condition p ∧
      (∀ a b c, Bou_100 q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let S : GrothendieckAddGroup M → Set ℝ := fun ξ =>
    {c | ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ Bou_100 q a b c}
  have eva_108 : ∀ ξ, (S ξ).Nonempty := fun ξ => by
    obtain ⟨a, b, h⟩ := exists_extension_with_degree ξ
    obtain ⟨r, hr⟩ := hei_109 b
    exact ⟨q a - r, a, b, h, fun u => by linarith [hsub a u, hr u]⟩
  have log_height_add_le_of_finrank_le : ∀ ξ η, ∀ c ∈ S ξ, ∀ c' ∈ S η, c + c' ∈ S (ξ + η) := by
    rintro ξ η c ⟨a, b, h, hr⟩ c' ⟨a', b', h', hr'⟩
    exact ⟨a + a', b + b', by rw [map_add, map_add, ← h, ← h', add_add_add_comm], hr.add hr'⟩
  have house_zero_2 : ∀ c ∈ S 0, 0 ≤ c := by
    rintro c ⟨a, b, h, hr⟩
    obtain ⟨z, hz⟩ := grothendieck_of_eq_iff.1 ((zero_add _).symm.trans h)
    have := hr.comparison_add_left z 0
    rw [hz] at this
    linarith
  have hb : ∀ ξ, BddBelow (S ξ) := fun ξ => by
    obtain ⟨c', hc'⟩ := eva_108 (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := log_height_add_le_of_finrank_le _ _ c hc c' hc'
    rw [add_neg_cancel] at this
    linarith [house_zero_2 _ this]
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_, fun a b c h => ?_, fun a => ?_⟩
  · have h : ∀ c ∈ S ξ, sInf (S (ξ + η)) - c ≤ sInf (S η) := fun c hc =>
      le_csInf (eva_108 _) fun c' hc' => by linarith [csInf_le (hb _) (log_height_add_le_of_finrank_le _ _ c hc c' hc')]
    have : sInf (S (ξ + η)) - sInf (S η) ≤ sInf (S ξ) := le_csInf (eva_108 _) fun c hc => by linarith [h c hc]
    linarith
  · exact csInf_le (hb _) ⟨a, b, sub_add_cancel _ _, h⟩
  · refine le_csInf (eva_108 _) ?_
    rintro c ⟨a', b, h, hr⟩
    rw [← map_add] at h
    obtain ⟨z, hz⟩ := grothendieck_of_eq_iff.1 h
    obtain ⟨r, hw⟩ := hei_109 (z + b)
    refine local_quantity_le h_le_8751 hw ?_
    rw [add_left_comm, hz]
    exact hr.comparison_add_left z

def trace_span_of_paired_scalars (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section trace_span_of_paired_scalars
variable {X : AddSubmonoid (M × ℝ)} (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem trace_span_le_translate (a : M) {x : M × ℝ} (hx : x ∈ X) : trace_span_of_paired_scalars X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem Bou_100.trace_span_of_paired_scalars (h : Bou_100 q a b c) : Bou_100 (trace_span_of_paired_scalars X q) a b c := fun u => by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  have h₁ := trace_span_le_translate hb (a + u) x.2
  have h₂ := h (u + x.1.1)
  rw [← add_assoc, ← add_assoc] at h₂
  linarith

theorem trace_span_subadditive (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    trace_span_of_paired_scalars X q (a + b) ≤ trace_span_of_paired_scalars X q a + trace_span_of_paired_scalars X q b := by
  refine le_ciInf_add_ciInf fun x y => (trace_span_le_translate hb _ (X.add_mem x.2 y.2)).trans ?_
  have := hsub (a + x.1.1) (b + y.1.1)
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  linarith

theorem twice_trace_span_le_double (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_le_8751 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * trace_span_of_paired_scalars X q a ≤ trace_span_of_paired_scalars X q (a + a) := by
  refine le_ciInf fun x => ?_
  have h₁ := trace_span_le_translate hb a x.2
  have h₂ := h_le_8751 (a + x.1.1)
  have h₃ := hsub (a + a + x.1.1) x.1.1
  rw [add_add_add_comm, ← add_assoc] at h₂
  linarith [hX _ x.2]

theorem trace_span_add_lower_bound {x : M × ℝ} (hx : x ∈ X) (u : M) : trace_span_of_paired_scalars X q u + x.2 ≤ trace_span_of_paired_scalars X q (x.1 + u) := by
  refine le_ciInf fun y => ?_
  have := trace_span_le_translate hb u (X.add_mem hx y.2)
  rw [Prod.fst_add, Prod.snd_add, ← add_assoc, add_comm u] at this
  linarith

end trace_span_of_paired_scalars

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
