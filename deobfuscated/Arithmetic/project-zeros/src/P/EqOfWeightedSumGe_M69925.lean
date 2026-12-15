module

public import P.TraceSpanOfPairedScalars_M94940

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

open Algebra

variable {M L : Type*} [AddCommMonoid M] [Fintype L] {w : L → ℝ} {B : AddSubmonoid (M × ℝ)}

theorem eq_of_weighted_sum_ge (hw : ∀ ℓ, 0 < w ℓ) {t : L → ℝ} {r : ℝ} (hle : ∀ ℓ, t ℓ ≤ r)
    (has_independent_restrictions : (∑ ℓ, w ℓ) * r ≤ ∑ ℓ, w ℓ * t ℓ) (ℓ : L) : t ℓ = r := by
  refine (hle ℓ).antisymm (not_lt.1 fun h => (not_lt.2 has_independent_restrictions) ?_)
  rw [sum_mul]
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨ℓ, mem_univ _, mul_lt_mul_of_pos_left h (hw ℓ)⟩

theorem weighted_subadditive_separation (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (h_le_8751 : ∀ ℓ a, 2 * q ℓ a ≤ q ℓ (a + a)) (hei_109 : ∀ ℓ b, ∃ r, ∀ u, q ℓ u + r ≤ q ℓ (b + u))
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, Bou_100 (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  classical
  choose p hp hrel hqp using fun ℓ => exists_subadditive_group_function (hsub ℓ) (h_le_8751 ℓ) (hei_109 ℓ)
  have hp0 : ∀ ℓ, p ℓ 0 = 0 := fun ℓ =>
    (by simpa using hrel ℓ 0 0 0 (Bou_100.exists_root_reflection_matrix _ 0) : p ℓ 0 ≤ 0).antisymm (hp ℓ).nonneg_at_zero
  obtain ⟨f, hfP, hfB⟩ := exists_dominated_additive_map (p := fun ξ : L → GrothendieckAddGroup M =>
      ∑ ℓ, w ℓ * p ℓ (ξ ℓ))
    (fun ξ η => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun ℓ _ => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hp ℓ _ _) (hw ℓ).le)
    (by simp [hp0])
    ((AddMonoidHom.pi fun _ => GrothendieckAddGroup.of.comp (AddMonoidHom.fst M ℝ)).comp
      B.subtype) ((AddMonoidHom.snd M ℝ).comp B.subtype) fun s => by
      rw [← map_multiset_sum, ← map_multiset_sum]
      exact (hB _ s.sum.2).trans
        (sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hqp ℓ _) (hw ℓ).le)
  have hf1 : ∀ ℓ ξ, (w ℓ)⁻¹ * f (Pi.single ℓ ξ) ≤ p ℓ ξ := fun ℓ ξ => by
    rw [inv_mul_le_iff₀ (hw ℓ)]
    refine (hfP _).trans_eq ?_
    rw [sum_eq_single ℓ (fun b _ hb => by simp [Pi.single_eq_of_ne hb, hp0]) (by simp),
      Pi.single_eq_same]
  refine ⟨fun ℓ => (AddMonoidHom.mulLeft (w ℓ)⁻¹).comp
    ((f.comp (AddMonoidHom.single _ ℓ)).comp GrothendieckAddGroup.of),
    fun ℓ a b c h => ?_, fun x hx => (hfB ⟨x, hx⟩).trans_eq ?_⟩
  · have := (hf1 ℓ _).trans (hrel ℓ a b c h)
    rw [Pi.single_sub, map_sub, mul_sub] at this
    exact sub_le_iff_le_add'.1 this
  · exact (congrArg f (univ_sum_single fun _ : L => GrothendieckAddGroup.of x.1).symm).trans
      ((map_sum f _ _).trans (sum_congr rfl fun ℓ _ => (mul_inv_cancel_left₀ (hw ℓ).ne' _).symm))

def weighted_constraint_submonoid (w : L → ℝ) (B : AddSubmonoid (M × ℝ)) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b) (h0 : ∀ ℓ, q ℓ 0 = 0) : AddSubmonoid (M × ℝ) where
  carrier := {x | (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2}
  zero_mem' := ⟨by rw [Prod.snd_zero, mul_zero]; exact B.zero_mem, fun ℓ => (h0 ℓ).le⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [Prod.snd_add, mul_add]; exact B.add_mem hx.1 hy.1,
    fun ℓ => (hsub ℓ _ _).trans (add_le_add (hx.2 ℓ) (hy.2 ℓ))⟩

theorem weighted_constraint_saturation (hw : ∀ ℓ, 0 < w ℓ) {q : L → M → ℝ} (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    {X : AddSubmonoid (M × ℝ)} (hX : ∀ x ∈ X, (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * trace_span_of_paired_scalars X (q ℓ) x.1 := by
  classical
  intro x hx
  have : Nonempty X := ⟨0⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < ∑ ℓ, w ℓ + 1 := by linarith [sum_nonneg fun ℓ (_ : ℓ ∈ univ) => (hw ℓ).le]
  have h2 := div_mul_cancel₀ ε h1.ne'
  have h3 := div_pos hε h1
  choose d hd using fun ℓ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (trace_span_of_paired_scalars X (q ℓ) x.1) h3)
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ ℓ, (d ℓ : M × ℝ) := ⟨_, rfl⟩
  have hq : ∀ ℓ, q ℓ (x.1 + D.1) ≤ q ℓ (x.1 + (d ℓ).1.1) - (d ℓ).1.2 + D.2 := fun ℓ => by
    have := (hX _ (X.sum_mem fun galois_coordinate_eq (_ : galois_coordinate_eq ∈ univ.erase ℓ) => (d galois_coordinate_eq).2)).2 ℓ
    have := hsub ℓ (x.1 + (d ℓ).1.1) (∑ galois_coordinate_eq ∈ univ.erase ℓ, (d galois_coordinate_eq : M × ℝ)).1
    rw [hD, ← add_sum_erase _ _ (mem_univ ℓ), Prod.fst_add, Prod.snd_add, ← add_assoc]
    linarith
  have hz := hB _ (B.add_mem hx (hX D (hD ▸ X.sum_mem fun ℓ _ => (d ℓ).2)).1)
  simp only [Prod.fst_add, Prod.snd_add] at hz
  have : ∑ ℓ, w ℓ * q ℓ (x.1 + D.1) ≤
      ∑ ℓ, w ℓ * trace_span_of_paired_scalars X (q ℓ) x.1 + (ε / (∑ ℓ, w ℓ + 1) + D.2) * ∑ ℓ, w ℓ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun ℓ _ => by nlinarith [hq ℓ, hd ℓ, hw ℓ]
  linarith

theorem bounded_correspondence_reduction (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (h_le_8751 : ∀ ℓ a, q ℓ (a + a) = 2 * q ℓ a)
    (hei_109 : ∀ a, ∃ d r, (d, (∑ ℓ, w ℓ) * r) ∈ B ∧ (∀ ℓ, q ℓ d ≤ r) ∧ ∀ ℓ, Bou_100 (q ℓ) d a 0)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, Bou_100 (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  have h0 : ∀ ℓ, q ℓ 0 = 0 := fun ℓ => by have := h_le_8751 ℓ 0; rw [add_zero] at this; linarith
  let X := weighted_constraint_submonoid w B q hsub h0
  have hmem : ∀ x, x ∈ X ↔ (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2 :=
    fun _ => Iff.rfl
  have hb : ∀ ℓ a, BddBelow (Set.range fun y : X => q ℓ (a + y.1.1) - y.1.2) := fun ℓ a => by
    obtain ⟨d, r, h_loc_15222, hdi_100, hrel⟩ := hei_109 a
    refine ⟨r, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h := (hmem _).1 (X.add_mem ((hmem (d, r)).2 ⟨h_loc_15222, hdi_100⟩) y.2)
    have := eq_of_weighted_sum_ge hw (t := fun ℓ => q ℓ _) h.2 (hB _ h.1) ℓ
    simp only [Prod.fst_add, Prod.snd_add] at this
    beta_reduce
    linarith [hrel ℓ y.1.1]
  obtain ⟨Δ, hΔ, h_loc_6577⟩ := weighted_subadditive_separation hw (fun ℓ => trace_span_of_paired_scalars X (q ℓ))
    (fun ℓ => trace_span_subadditive (hb ℓ) (hsub ℓ))
    (fun ℓ => twice_trace_span_le_double (hb ℓ) (hsub ℓ) (fun a => (h_le_8751 ℓ a).ge)
      fun x hx => ((hmem x).1 hx).2 ℓ) (fun ℓ b => by
        obtain ⟨d, r, h_loc_15222, hdi_100, hrel⟩ := hei_109 b
        exact ⟨r, fun u => (trace_span_add_lower_bound (hb ℓ) ((hmem (d, r)).2 ⟨h_loc_15222, hdi_100⟩) u).trans
          ((Bou_100.trace_span_of_paired_scalars (hb ℓ) (hrel ℓ) u).trans_eq (add_zero _))⟩)
    (weighted_constraint_saturation hw hsub (fun x hx => (hmem x).1 hx) hB)
  exact ⟨Δ, fun ℓ a b c h => hΔ ℓ a b c (Bou_100.trace_span_of_paired_scalars (hb ℓ) h), h_loc_6577⟩

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
