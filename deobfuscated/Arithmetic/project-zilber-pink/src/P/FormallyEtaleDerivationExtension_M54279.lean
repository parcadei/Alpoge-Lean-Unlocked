module

public import P.SymmRelTriangle_M71159
public import P.ExistsSurjectiveOrderRepresentation_M93497

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.MatrixSubspaces_1
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_le_of_rel_zero {M : RelativeSubmoduleMeasure.{u} R} {A A' B B' : M.toint_102.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle_1 M A A' B).trans (add_le_add le_rfl (rel_triangle_1 M A' B' B))

def congr (M : RelativeSubmoduleMeasure.{u} R) : M.toint_102.SubmodulePreorder where
  le A B := M.rel A B = 0
  of_le := fun h => M.ree_100 h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((rel_le_of_rel_zero (A := A) (A' := B) (B := C) h (M.ree_100 le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((rel_inf_le_2 M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((rel_finset_sup_le_integral M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((rel_map_le M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((rel_comap_le M t _ _).trans_eq h)

theorem relation_transfer_along_embedding {M : RelativeSubmoduleMeasure.{u} R} {N : int_102.{u} R} (φ : M.toint_102.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : SubobjectDistanceAxioms N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.ree_100 inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.rel_inf_right]
  · intro ι _ X Y Z h_le_5853 hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf h_le_5853 (h_le_5853.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← int_102.Hom.map_polynomial_action, ← SupHomClass.map_sup, ← int_102.Hom.matrix_identity_2, hr, hr, M.rel_map]

private theorem exists_monotone_lift {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem monotone_chain_completeness_transfer {M N : RelativeSubmoduleMeasure.{u} R} (hM : M.MonotoneChainCompleteness) (φ : M.toint_102.Hom N.toint_102)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.MonotoneChainCompleteness := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_le_6884⟩ := exists_monotone_lift (hs ι) hA
    obtain rfl := funext h_le_6884
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_le_6884⟩ := exists_monotone_lift (α := (M.toint_102.Sub ι)ᵒᵈ)
      (β := (N.toint_102.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (h_le_6884 n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem exists_complete_strict_rank_quotient (M : RelativeSubmoduleMeasure.{u} R) (h : M.MonotoneChainCompleteness) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := int_102.exists_surjective_order_representation M.toint_102 (MatrixSubspaces_1.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.toint_102.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toint_102.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (rel_le_of_rel_zero (key (e _)) (key (e _).symm))
      (rel_le_of_rel_zero (key (e _).symm) (key (e _)))
  let P : RelativeSubmoduleMeasure.{u} R := RelativeSubmoduleMeasure.reindex_bounded_family N r (relation_transfer_along_embedding φ hs hr)
  refine ⟨{ toRelativeSubmoduleMeasure := P, strict := ?_, complete := monotone_chain_completeness_transfer (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : int_102.{u} R} {N : RelativeSubmoduleMeasure.{u} R} {P : CompleteStrictRank.{u} R} {φ : M.Hom N.toint_102} {ψ : M.Hom P.toint_102}
  {c : ℝ≥0}

theorem exists_approximating_sequence (hφ : ∀ B : N.toint_102.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.toint_102.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendsto_const_mul_ennreal {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem edist_eq_scaled_edist
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, h, h, mul_add]

theorem exists_common_limit_image
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toint_102.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toint_102.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (edist_eq_scaled_edist h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using MatrixSubspaces_1.tendsto_const_mul_ennreal c hb₀⟩
  obtain ⟨C, hC⟩ := exists_ultralimit_functional P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (MatrixSubspaces_1.tendsto_const_mul_ennreal c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← edist_eq_scaled_edist h]
  exact edist_triangle _ _ _

theorem formally_etale_derivation_extension
    (hφ : ∀ ι [Fintype ι] (B : N.toint_102.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toint_102.Hom P.toint_102, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.toint_102.Sub ι) => exists_approximating_sequence (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.toint_102.Sub ι) => exists_common_limit_image (h ι) ⟨_, ha ι B⟩
  have normalized_action_eq_map_1 (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    subobject_limit_unique (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toint_102.Hom P.toint_102 :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => subobject_limit_unique (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendsto_sup_1 (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              tendsto_sup_1 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => subobject_limit_unique (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendsto_inf_1 (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              tendsto_inf_1 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using normalized_action_eq_map_1 ι ⊤
          map_bot' := by simpa using normalized_action_eq_map_1 ι ⊥ }
      map_polynomial_action := fun t X => subobject_limit_unique (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [int_102.Hom.map_polynomial_action] using tendsto_matrix_map t (ha _ X)))
        (by simp only [int_102.Hom.map_polynomial_action]; exact tendsto_matrix_map t (hF _ _ _ (ha _ X)))
      matrix_identity_2 := fun t Y => subobject_limit_unique (hF _ _ (fun n => (a _ Y n).exi_108 t)
        (by simpa only [int_102.Hom.matrix_identity_2] using tendsto_matrix_preimage t (ha _ Y)))
        (by simp only [int_102.Hom.matrix_identity_2]; exact tendsto_matrix_preimage t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨normalized_action_eq_map_1, fun ι _ X Y => tendsto_nhds_unique
    (tendsto_rel_zero_of_map (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using MatrixSubspaces_1.tendsto_const_mul_ennreal c (tendsto_rel_zero_of_map (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, h_loc_18004⟩
  refine int_102.Hom.ext fun ι _ X => subobject_limit_unique ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, h_loc_18004, h_loc_18004, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end Ari_102.MatrixSubspaces_1
