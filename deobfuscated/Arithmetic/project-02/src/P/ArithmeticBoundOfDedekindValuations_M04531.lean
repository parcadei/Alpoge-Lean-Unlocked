import P.ExistsValuationAdaptedCoordinates_M66415
import P.LocallyPathConnectedOfLocalHomeomorph_M51814
import P.SpanComparisonOfJointInjectivity_M31508
import P.ClopenTranslateDecomposition_M03206

noncomputable section

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core
open MvPolynomialContinuity_1 FinitelyGeneratedSpans MeasureContinuity_7

theorem arithmetic_bound_of_dedekind_valuations : subfield_continuity_condition := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have h_loc_10773 : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have h_loc_8403 : ∀ j (h : i ≤ j) g y, A.con_101 h (e j g y) = e i g (A.con_101 h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have h_loc_1551 : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.IterateUpperBound i := Quotient.mk'' a with h_arg_4264
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have h_loc_4166 : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have h_ne_138 : F.Finite := Set.finite_of_encard_eq_coe h_loc_4166
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (h_ne_138.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [h_arg_4264, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have h_mem_1862 : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, h_loc_10773]
  have h_loc_2541 : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [image_connected_component_in S _ (h_mem_1862 k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [h_loc_10773]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have nonvanishing_on_closed_ball_of_frequently : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    clopen_component_of_preimage hU.1 h_loc_1551 z
  have h_loc_6563 : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' h_loc_7969
    have h1 : e i (g k) y ∈ k.1 := h_loc_2541 k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [h_loc_7969, ← h_loc_2541 k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have h_exists_102 : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := exists_lift_in_connected_component hU h_loc_1551 hw hz
    have definable_irreducible_chart_criterion : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ definable_irreducible_chart_criterion⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ definable_irreducible_chart_criterion⟩) '' connectedComponentIn S z := by
      rw [h_loc_2541]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le h_ne_138
      _ = (A.N i).index := by rw [Set.ncard_def, h_loc_4166]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, BoundaryClosedFlags.α, hpI, h_loc_10773]
    have wed_100 := chart_density_scaling (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (clopen_translate_decomposition (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI h_mem_1862 h0 nonvanishing_on_closed_ball_of_frequently h_loc_6563 h_exists_102 _ (hinv s ε)).2
    exact wed_100.symm.le
  · have hcomp : A.proj i ∘ A.con_101 h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have h_loc_740 : Continuous (A.con_101 h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.con_101 h) =
        BoundaryClosedFlags.mk (A.con_101 h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show BoundaryClosedFlags.mk _ ((U.p ∘ A.proj i) ∘ A.con_101 h) U.Δ = BoundaryClosedFlags.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have h_le_8376 : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [h_loc_10773]
    have h_loc_13750 : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [h_loc_10773]
    have h_subset_140 : A.con_101 h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have h_loc_8584 : IsClopen ((↑) ⁻¹' (A.con_101 h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have h_mem_2363 : ∀ y : (U.pull (A.proj j)).Ω, A.con_101 h y.1 ∈ S := fun y => by
        show A.proj i (A.con_101 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      nonvanishing_on_closed_ball_of_frequently.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.con_101 h y, h_mem_2363 y⟩ : S))
        (Continuous.subtype_mk (h_loc_740.comp continuous_subtype_val) h_mem_2363)
    have h_loc_10341 : ∀ (k k' : 𝒞) y y', y ∈ A.con_101 h ⁻¹' connectedComponentIn S z →
        y' ∈ A.con_101 h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' h_loc_7969
      refine h_loc_6563 k k' _ _ hy hy' ?_
      rw [← h_loc_8403, ← h_loc_8403, h_loc_7969]
    have h_exists_202 : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.con_101 h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.con_101 h y ∈ S := by
        show A.proj i (A.con_101 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := h_exists_102 _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.con_101 h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← h_loc_8403, Homeomorph.apply_symm_apply, hk]
      show A.con_101 h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (clopen_translate_decomposition (U.pull (A.proj j)) (A.con_101 h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) h_le_8376 h_loc_13750 h_subset_140 h_loc_8584 h_loc_10341 h_exists_202 (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, h_loc_10773]).1
    rw [hreg, this]
    exact le_rfl

end w_arith.PolynomialLinearAlgebra_1.Core
