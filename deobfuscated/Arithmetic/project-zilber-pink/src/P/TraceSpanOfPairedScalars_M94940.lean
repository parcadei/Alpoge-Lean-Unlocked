module

public import P.NegApplyNegLe_M96956

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

open Algebra

variable {M : Type*} [AddCommMonoid M]

def Bou_100 (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem Bou_100.exists_root_reflection_matrix (q : M → ℝ) (a : M) : Bou_100 q a a 0 := fun u => by rw [add_zero]

theorem Bou_100.add (h : Bou_100 q a b c) (h' : Bou_100 q a' b' c') :
    Bou_100 q (a + a') (b + b') (c + c') := fun u => by
  have := h (a' + u)
  have := h' (b + u)
  abel_nf at *
  linarith

theorem Bou_100.comparison_add_left (h : Bou_100 q a b c) (z : M) : Bou_100 q (z + a) (z + b) c := fun u => by
  have := h (z + u)
  abel_nf at *
  linarith

theorem grothendieck_of_eq_iff :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨⟨z, trivial⟩, h⟩⟩

theorem exists_extension_with_degree (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨x, hx⟩ := (AddLocalization.addMonoidOf ⊤).surj ξ
  exact ⟨x.1, x.2, hx⟩

theorem local_quantity_le (h_le_8751 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ}
    (hw : ∀ u, q u + r ≤ q (w + u)) (h : Bou_100 q (a + w) w c) : q a ≤ c := by
  have hn (n : ℕ) : q (w + n • a) ≤ q w + n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', add_left_comm, ← add_assoc]
      push_cast
      linarith [h (n • a)]
  have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
      linarith [h_le_8751 (2 ^ k • a)]
  by_contra! hlt
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
  have := hn (2 ^ k)
  push_cast at this
  linarith [hw (2 ^ k • a), hk k]

theorem exists_subadditive_group_function (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (h_le_8751 : ∀ a, 2 * q a ≤ q (a + a)) (hei_109 : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, group_function_condition p ∧
      (∀ a b c, Bou_100 q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  obtain ⟨S, hS⟩ : ∃ S : GrothendieckAddGroup M → Set ℝ, ∀ ξ c, c ∈ S ξ ↔
      ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ Bou_100 q a b c :=
    ⟨fun ξ c => ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ Bou_100 q a b c,
      fun _ _ => Iff.rfl⟩
  have eva_108 (ξ) : (S ξ).Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_extension_with_degree ξ
    obtain ⟨r, hr⟩ := hei_109 b
    exact ⟨q a - r, (hS _ _).2 ⟨a, b, hab, fun u => by linarith [hsub a u, hr u]⟩⟩
  have log_height_add_le_of_finrank_le {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨a', b', hab', h'⟩ := (hS _ _).1 hc'
    exact (hS _ _).2 ⟨_, _, by rw [map_add, map_add, ← hab, ← hab']; abel, h.add h'⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := eva_108 (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := log_height_add_le_of_finrank_le hc hc'
    rw [add_neg_cancel, hS] at this
    obtain ⟨a, b, hab, h⟩ := this
    rw [zero_add, eq_comm, grothendieck_of_eq_iff] at hab
    obtain ⟨z, hz⟩ := hab
    have := h.comparison_add_left z 0
    rw [hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ((hS _ _).2 ⟨a, b, sub_add_cancel _ _, h⟩),
    fun a => le_csInf (eva_108 _) fun c hc => ?_⟩
  · exact sub_le_iff_le_add.1 (le_csInf (eva_108 ξ) fun c hc => sub_le_comm.1
      (le_csInf (eva_108 η) fun c' hc' => sub_le_iff_le_add'.2 (csInf_le (hbdd _) (log_height_add_le_of_finrank_le hc hc'))))
  · obtain ⟨a', b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨z, hz⟩ := grothendieck_of_eq_iff.1 ((map_add _ _ _).trans hab)
    obtain ⟨r, hr⟩ := hei_109 (z + b)
    refine local_quantity_le h_le_8751 hr fun u => ?_
    have := h.comparison_add_left z u
    rw [← hz] at this
    abel_nf at this ⊢
    linarith

def trace_span_of_paired_scalars (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section trace_span_of_paired_scalars
variable {X : AddSubmonoid (M × ℝ)}
  (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem trace_span_le_translate (a : M) {x : M × ℝ} (hx : x ∈ X) : trace_span_of_paired_scalars X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem Bou_100.trace_span_of_paired_scalars (h : Bou_100 q a b c) : Bou_100 (trace_span_of_paired_scalars X q) a b c := fun u =>
  sub_le_iff_le_add.1 (le_ciInf fun x => by
    have := h (u + x.1.1)
    simp only [← add_assoc] at this
    linarith [trace_span_le_translate hb (a + u) x.2])

theorem trace_span_subadditive (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    trace_span_of_paired_scalars X q (a + b) ≤ trace_span_of_paired_scalars X q a + trace_span_of_paired_scalars X q b :=
  sub_le_iff_le_add.1 (le_ciInf fun x => sub_le_comm.1 (le_ciInf fun y => by
    have h1 := trace_span_le_translate hb (a + b) (add_mem x.2 y.2)
    have := hsub (a + x.1.1) (b + y.1.1)
    rw [add_add_add_comm] at this
    simp only [Prod.fst_add, Prod.snd_add] at h1
    linarith))

theorem twice_trace_span_le_double (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_le_8751 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * trace_span_of_paired_scalars X q a ≤ trace_span_of_paired_scalars X q (a + a) :=
  le_ciInf fun x => by
    have := h_le_8751 (a + x.1.1)
    rw [add_add_add_comm, ← add_assoc] at this
    linarith [hsub (a + a + x.1.1) x.1.1, hX _ x.2, trace_span_le_translate hb a x.2]

theorem trace_span_add_lower_bound {x : M × ℝ} (hx : x ∈ X) (u : M) : trace_span_of_paired_scalars X q u + x.2 ≤ trace_span_of_paired_scalars X q (x.1 + u) :=
  le_ciInf fun y => by
    have := trace_span_le_translate hb u (add_mem hx y.2)
    simp only [Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    rw [add_comm u] at this
    linarith

end trace_span_of_paired_scalars

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
