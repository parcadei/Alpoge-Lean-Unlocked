import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace analytic_extension_condition_holds_2

open w_arith.PolynomialLinearAlgebra_1

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure OpenSectionFamily (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem OpenSectionFamily.section_apply_eq (h : OpenSectionFamily q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem OpenSectionFamily.preimage_eq_union_section_images (h : OpenSectionFamily q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.section_apply_eq i hb]

theorem OpenSectionFamily.is_open_section_image (h : OpenSectionFamily q O σ) (i : ι) {O' : Set B}
    (h_loc_12522 : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.section_apply_eq i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.section_apply_eq i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) h_loc_12522
  rw [h.preimage_eq_union_section_images]
  exact subset_iUnion (fun i => σ i '' O) i

theorem OpenSectionFamily.evenly_covered_of_open_sections (h : OpenSectionFamily q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.section_apply_eq z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.section_apply_eq i hc, e', h.section_apply_eq j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.is_open_section_image i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.preimage_eq_union_section_images]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.section_apply_eq z.2 z.1.2).symm

end Splitting


theorem local_sections_of_nonvanishing_discriminant {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} (hΔ : U.Δ ≠ 0)
    (h_mem_2487 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (Space_1 n))
      (σ : ι → Space_1 n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.evaluation_chart_condition O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.exists_nearby_value_with_bounded_finset ζ)) : U.radial_contraction_condition := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, h_mem_2487, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, h_mem_1303, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → Space_1 n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ h_mem_1303).1⟩
    have hτ (i : ι) {ζ : Space_1 n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine OpenSectionFamily.evenly_covered_of_open_sections (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ h_mem_1303
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.exists_nearby_value_with_bounded_finset ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => h_mem_2487 x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, h_mem_1303, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ h_mem_1303).image_eq]
      exact finite_univ.image _

theorem aeval_ternary_specialization {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem exists_ball_eval_ne_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : Space_1 n)
    (wed_100 : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v wed_100

theorem fin_one_fun_eq_const {X : Type} (f : X → Space_1 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : BoundaryClosedFlags B 1} {T : BoundaryClosedFlags Y 2}
  {q : Y → B}

theorem projection_eq_coordinate_pair (hS : boundary_flags_compatible C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem fiber_discriminant_eval (x : B) (ζ : Space_1 1) :
    MvPolynomial.eval ζ (fiber_flags C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [fiber_flags]
  rw [aeval_ternary_specialization]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem eval_joint_discriminant (F : BoundaryClosedFlags Y 1) (N : ℕ) (ζ : Space_1 N) :
    MvPolynomial.eval ζ (exists_joint_modular_model F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [exists_joint_modular_model, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem fiber_power_discriminant_eval (N : ℕ) (ξ : Space_1 (N + 1)) :
    MvPolynomial.eval ξ (fiber_power_flags C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [fiber_power_flags, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem eval_slice_discriminant {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (c : ℂ) (v : Space_1 n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [BoundaryClosedFlags.slice]
  rw [aeval_ternary_specialization]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem local_sections_of_radial_contraction (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) {graded_family_principle : Set (Space_1 1)}
    {h_loc_16842 : Fin C.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → B} (h_loc_25095 : ∀ a, C.evaluation_chart_condition graded_family_principle (h_loc_16842 a))
    (h_mem_1359 : ∀ η ∈ graded_family_principle, BijOn (fun a => h_loc_16842 a η) univ (C.exists_nearby_value_with_bounded_finset η)) {uniform_projective_property : Set (Space_1 2)}
    {τ : Space_1 2 → Y} (hτ : T.evaluation_chart_condition uniform_projective_property τ) {w : Space_1 2} (hw : w ∈ uniform_projective_property)
    (hw0 : (fun _ => w 0) ∈ graded_family_principle) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = h_loc_16842 a (fun _ => v 0) := by
  obtain ⟨-, -, -, h_loc_17455, -⟩ := l.analytic_family_specialization_1 1 B C hS.1
  have hy := hτ.2.2 w hw
  have h_loc_14388 : q (τ w) ∈ C.exists_nearby_value_with_bounded_finset (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, fin_one_fun_eq_const C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (h_mem_1359 _ hw0).surjOn h_loc_14388
  refine ⟨a, ?_⟩
  have h1 := h_loc_17455 graded_family_principle (h_loc_16842 a) (h_loc_25095 a) _ hw0
  have ha' : h_loc_16842 a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have h_loc_22810 : uniform_projective_property ∈ 𝓝 w := hτ.1.mem_nhds hw
  have h_loc_6168 : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt h_loc_22810, Filter.mem_of_superset h_loc_22810
      fun v wed_100 => (hτ.2.2 v wed_100).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp h_loc_6168, Filter.mem_of_superset h_loc_22810
      fun v wed_100 => (hS.2.2.2.1 _ (hτ.2.2 v wed_100).1).1⟩
  filter_upwards [hqc.eventually h1, h_loc_22810] with v wed_100 h_iff_47
  rw [fin_one_fun_eq_const C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v h_iff_47).1).2, (hτ.2.2 v h_iff_47).2] at wed_100
  exact wed_100.symm

theorem continuous_first_coordinate_tuple (N : ℕ) : Continuous fun ζ : Space_1 (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem continuous_coordinate_pair {N : ℕ} (j : Fin N) : Continuous fun ζ : Space_1 (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem injective_zero_succ_pair {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem fiber_power_radial_contraction (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) (N : ℕ) :
    (fiber_power_flags C T q N).radial_contraction_condition := by
  classical
  obtain ⟨h_loc_5678, -, hCs, h_loc_17455, -⟩ := l.analytic_family_specialization_1 1 B C hS.1
  obtain ⟨h_mem_894, -, hTs, hTi, -⟩ := l.analytic_family_specialization_1 2 Y T hS.2.1
  refine local_sections_of_nonvanishing_discriminant ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [fiber_power_flags]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (injective_zero_succ_pair j)
        (by rw [h, map_zero]))
  · rw [fiber_power_discriminant_eval]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [fin_one_fun_eq_const C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [projection_eq_coordinate_pair hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (fiber_power_flags C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (h_loc_5678.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (fiber_power_flags C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (h_mem_894.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [fiber_power_discriminant_eval] at hξ
  have h_mem_934 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have h_mem_1314 (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨eval_comp_const, h_loc_1135, h_loc_2820⟩ := exists_ball_eval_ne_zero C.Δ _ h_mem_934
  obtain ⟨h_loc_16842, h_loc_25095, h_mem_1359⟩ := hCs _ isOpen_ball (convex_ball _ _) h_loc_2820
  choose h_loc_7470 h_mem_771 h_arg_2263 using fun j => exists_ball_eval_ne_zero T.Δ _ (h_mem_1314 j)
  choose h_loc_21545 h_loc_23734 h_loc_2699 using fun j => hTs _ isOpen_ball (convex_ball _ _) (h_arg_2263 j)
  choose A hA using fun j k => local_sections_of_radial_contraction l hS h_loc_25095 h_mem_1359 (h_loc_23734 j k) (mem_ball_self (h_mem_771 j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self h_loc_1135)
  have exi_115 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) eval_comp_const ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_loc_7470 j) ∧
        ∀ k, q (h_loc_21545 j k ![ζ 0, ζ j.succ]) = h_loc_16842 (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) eval_comp_const :=
      (continuous_first_coordinate_tuple N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_loc_1135))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_loc_7470 j) := fun j =>
      (continuous_coordinate_pair j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (h_mem_771 j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (h_loc_21545 j k ![ζ 0, ζ j.succ]) = h_loc_16842 (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((continuous_coordinate_pair j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, h_loc_23149, hO, h_mem_1303⟩ := _root_.mem_nhds_iff.mp exi_115
  let σ : {x : Fin C.finrank_adjoin_le_card_of_galois_labels × (Fin N → Fin T.finrank_adjoin_le_card_of_galois_labels) // ∀ j, A j (x.2 j) = x.1} →
      Space_1 (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (h_loc_16842 i.1.1 (fun _ => ζ 0), fun j => h_loc_21545 j (i.1.2 j) ![ζ 0, ζ j.succ])
  have h_exists_69 : ∀ i, (fiber_power_flags C T q N).evaluation_chart_condition O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((h_loc_25095 i.1.1).2.1.comp (continuous_first_coordinate_tuple N).continuousOn fun ζ hζ => (h_loc_23149 hζ).1).prodMk
        (continuousOn_pi.2 fun j => (h_loc_23734 j (i.1.2 j)).2.1.comp (continuous_coordinate_pair j).continuousOn
          fun ζ hζ => ((h_loc_23149 hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := h_loc_23149 hζ
      refine ⟨⟨((h_loc_25095 _).2.2 _ h0).1, fun j => ⟨((h_loc_23734 j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (h_loc_21545 j (i.1.2 j) ![ζ 0, ζ j.succ]) = h_loc_16842 i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have analytic_geometry : C.p (h_loc_16842 i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((h_loc_25095 _).2.2 _ h0).2
        have h_loc_547 : ∀ j, T.p (h_loc_21545 j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((h_loc_23734 j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (h_loc_16842 i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (h_loc_21545 j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [analytic_geometry, h_loc_547]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, h_mem_1303, h_exists_69, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := h_loc_23149 hζ
    have e1 := h_loc_17455 _ _ (h_loc_25095 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (h_loc_23734 j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(fiber_power_flags C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(fiber_power_flags C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have h_loc_8439 : (fun _ : Fin 1 => (fiber_power_flags C T q N).p z 0) = C.p z.1 := (fin_one_fun_eq_const C.p z.1).symm
    have h_loc_114 (j : Fin N) : ![(fiber_power_flags C T q N).p z 0, (fiber_power_flags C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [projection_eq_coordinate_pair hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change h_loc_16842 i.1.1 (fun _ => (fiber_power_flags C T q N).p z 0) = z.1
      rw [h_loc_8439]
      exact h1
    · change h_loc_21545 j (i.1.2 j) ![(fiber_power_flags C T q N).p z 0, (fiber_power_flags C T q N).p z j.succ] = z.2 j
      rw [h_loc_114 j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := h_loc_23149 hζ
    refine ⟨fun i _ => ((h_exists_69 i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have complex_linear_part_basis : i.1.1 = i'.1.1 :=
        (h_mem_1359 _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have prime_bound_of_valuation_reduction : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (h_loc_2699 j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext complex_linear_part_basis (funext prime_bound_of_valuation_reduction))
    · have h_lt_49 : (fiber_power_flags C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [fin_one_fun_eq_const C.p z.1, ← h_lt_49]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [projection_eq_coordinate_pair hS (hz.1.2 j).1, (hz.1.2 j).2, ← h_lt_49]
        rfl
      obtain ⟨a, -, ha⟩ := (h_mem_1359 _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (h_loc_2699 j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (h_mem_1359 _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem fiber_radial_contraction (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) {x : B} (hx : x ∈ C.Ω) :
    (fiber_flags C T q x).radial_contraction_condition := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.analytic_family_specialization_1 1 B C hS.1
  obtain ⟨h_mem_894, -, hTs, hTi, -⟩ := l.analytic_family_specialization_1 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := fin_one_fun_eq_const C.p x
  refine local_sections_of_nonvanishing_discriminant (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [fiber_discriminant_eval]
    have h := hS.2.1.2.1 y hy.1
    rw [projection_eq_coordinate_pair hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (h_mem_894.mono fun y hy => hy.1)
  · rw [fiber_discriminant_eval] at hη
    obtain ⟨eval_comp_const, h_loc_1135, h_loc_2820⟩ := exists_ball_eval_ne_zero C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨h_loc_16842, h_loc_25095, h_mem_1359⟩ := hCs _ isOpen_ball (convex_ball _ _) h_loc_2820
    obtain ⟨h_loc_7470, h_mem_771, h_arg_2263⟩ := exists_ball_eval_ne_zero T.Δ ![C.p x 0, η 0] hη
    obtain ⟨h_loc_21545, h_loc_23734, h_loc_2699⟩ := hTs _ isOpen_ball (convex_ball _ _) h_arg_2263
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) eval_comp_const := mem_ball_self h_loc_1135
    obtain ⟨a0, -, ha0⟩ := (h_mem_1359 _ hc0).surjOn (show x ∈ C.exists_nearby_value_with_bounded_finset (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      local_sections_of_radial_contraction l hS h_loc_25095 h_mem_1359 (h_loc_23734 k) (mem_ball_self h_mem_771) (by simpa using hc0)
    have hρ : Continuous fun ζ : Space_1 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have exi_115 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_loc_7470 ∧
        ∀ k, q (h_loc_21545 k ![C.p x 0, ζ 0]) = h_loc_16842 (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_loc_7470 :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_mem_771))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, h_loc_23149, hO, h_mem_780⟩ := _root_.mem_nhds_iff.mp exi_115
    have h_exists_69 : ∀ k : {k : Fin T.finrank_adjoin_le_card_of_galois_labels // A k = a0},
        (fiber_flags C T q x).evaluation_chart_condition O (fun ζ => h_loc_21545 k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (h_loc_23734 k.1).2.1.comp hρ.continuousOn fun ζ hζ => (h_loc_23149 hζ).1, fun ζ hζ => ?_⟩
      have hm := (h_loc_23734 k.1).2.2 _ (h_loc_23149 hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(h_loc_23149 hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (h_loc_21545 k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.finrank_adjoin_le_card_of_galois_labels // A k = a0}, inferInstance, O, fun k ζ => h_loc_21545 k.1 ![C.p x 0, ζ 0], hO,
      h_mem_780, h_exists_69, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (h_loc_23734 k.1) _ (h_loc_23149 hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := projection_eq_coordinate_pair hS hy.1
        rwa [hy.2] at h
      show h_loc_21545 k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((h_exists_69 k).2.2 ζ hζ).1, ((h_exists_69 k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((h_loc_2699 _ (h_loc_23149 hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (fiber_flags C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [projection_eq_coordinate_pair hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (h_loc_2699 _ (h_loc_23149 hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have h_loc_24641 : A k = a0 := (h_mem_1359 _ hc0).injOn (mem_univ _) (mem_univ _)
        (((h_loc_23149 hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, h_loc_24641⟩, mem_univ _, hk⟩

theorem joint_radial_contraction (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) (N : ℕ) :
    (exists_joint_modular_model F N).radial_contraction_condition := by
  classical
  obtain ⟨h_loc_15404, -, hFs, hFi, -⟩ := l.analytic_family_specialization_1 1 Y F hF
  refine local_sections_of_nonvanishing_discriminant ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [exists_joint_modular_model]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [eval_joint_discriminant]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [fin_one_fun_eq_const F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (h_loc_15404.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [eval_joint_discriminant] at hζ
    have h_loc_19745 : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => exists_ball_eval_ne_zero F.Δ _ (h_loc_19745 j)
    choose h_loc_14500 h_loc_48 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : Space_1 N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have exi_115 : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, h_loc_23149, hO, h_mem_2122⟩ := _root_.mem_nhds_iff.mp exi_115
    have h_exists_69 : ∀ k : Fin N → Fin F.finrank_adjoin_le_card_of_galois_labels,
        (exists_joint_modular_model F N).evaluation_chart_condition O (fun ζ' j => h_loc_14500 j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (h_loc_48 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => h_loc_23149 h j, fun ζ' h => ⟨fun j => ((h_loc_48 j (k j)).2.2 _ (h_loc_23149 h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (h_loc_14500 j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((h_loc_48 j (k j)).2.2 _ (h_loc_23149 h j)).2]
    refine ⟨Fin N → Fin F.finrank_adjoin_le_card_of_galois_labels, inferInstance, O, fun k ζ' j => h_loc_14500 j (k j) (fun _ => ζ' j), hO,
      h_mem_2122, h_exists_69, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(exists_joint_modular_model F N).Ω] (fun j => h_loc_14500 j (k j) (fun _ => ζ' j)),
          h_loc_14500 j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(exists_joint_modular_model F N).Ω] (fun j => h_loc_14500 j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (h_loc_14500 j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (h_loc_48 j (k j)) _ (h_loc_23149 h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show h_loc_14500 j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← fin_one_fun_eq_const F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (h_exists_69 k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (h_loc_23149 h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (exists_joint_modular_model F N).p y = ζ' := hy.2
      have h_loc_23498 : ∀ j, y j ∈ F.exists_nearby_value_with_bounded_finset (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [fin_one_fun_eq_const F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (h_loc_23149 h j)).surjOn (h_loc_23498 j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem measurable_fiber_tsum_2 (l : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n}
    (hU : U.radial_contraction_condition) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem fiber_power_zero_locus_bound {N : ℕ} (t : ℂ) (ζ : Space_1 N) (z : B × (Fin N → Y)) :
    z ∈ (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons t ζ) ↔
      z.1 ∈ C.exists_nearby_value_with_bounded_finset (fun _ => t) ∧ z.2 ∈ (exists_joint_modular_model (fiber_flags C T q z.1) N).exists_nearby_value_with_bounded_finset ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h_loc_24669 : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : Space_1 (N + 1)) := h3
    rw [Fin.cons_inj] at h_loc_24669
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [fin_one_fun_eq_const C.p z.1, h_loc_24669.1]⟩, fun j => h2 j, h_loc_24669.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : Space_1 (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem fiber_sum_over_product {N : ℕ} (t : ℂ) (ζ : Space_1 N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons t ζ), G z =
      ∑' x : C.exists_nearby_value_with_bounded_finset (fun _ => t), ∑' y : (exists_joint_modular_model (fiber_flags C T q x) N).exists_nearby_value_with_bounded_finset ζ, G (x, y) := by
  let e : (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons t ζ) ≃
      Σ x : C.exists_nearby_value_with_bounded_finset (fun _ => t), (exists_joint_modular_model (fiber_flags C T q x) N).exists_nearby_value_with_bounded_finset ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((fiber_power_zero_locus_bound t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((fiber_power_zero_locus_bound t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (fiber_power_zero_locus_bound t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.exists_nearby_value_with_bounded_finset (fun _ => t), (exists_joint_modular_model (fiber_flags C T q x) N).exists_nearby_value_with_bounded_finset ζ => G (w.1.1, w.2.1)))

theorem fiber_power_tsum_cons (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (fiber_power_flags C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons t ζ), G z =
      ∑' x : C.exists_nearby_value_with_bounded_finset (fun _ => t), (exists_joint_modular_model (fiber_flags C T q x) N).paired_integrals_eq_diagonal fun y => G (x, y) := by
  have : Countable (C.exists_nearby_value_with_bounded_finset fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.exists_nearby_value_with_bounded_finset (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (exists_joint_modular_model (fiber_flags C T q x) N).exists_nearby_value_with_bounded_finset ζ, G (x, y)) := fun x =>
    (measurable_fiber_tsum_2 l (joint_radial_contraction l (fiber_radial_contraction l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.exists_nearby_value_with_bounded_finset (fun _ => t),
          ∑' y : (exists_joint_modular_model (fiber_flags C T q x) N).exists_nearby_value_with_bounded_finset ζ, G (x, y) :=
        lintegral_congr fun ζ => fiber_sum_over_product t ζ G
    _ = _ := lintegral_tsum hm


theorem iterated_fiber_sum (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (fiber_power_flags C T q N).Ω) :
    (fiber_power_flags C T q N).paired_integrals_eq_diagonal G =
      C.paired_integrals_eq_diagonal fun x => (exists_joint_modular_model (fiber_flags C T q x) N).paired_integrals_eq_diagonal fun y => G (x, y) := by
  set S : Space_1 (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset ξ, G z with h_loc_17124
  have hmeas : Measurable S := measurable_fiber_tsum_2 l (fiber_power_radial_contraction l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (Space_1 (N + 1)))
      (volume : Measure (ℂ × Space_1 N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × Space_1 N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (Space_1 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (fiber_power_flags C T q N).paired_integrals_eq_diagonal G = ∫⁻ w : ℂ × Space_1 N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × Space_1 N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [BoundaryClosedFlags.paired_integrals_eq_diagonal, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, h_loc_17124]
  exact fiber_power_tsum_cons l hS hG t

theorem fiber_eq_power_fiber_cons {N : ℕ} (c : ℂ) (ζ : Space_1 N) :
    ((fiber_power_flags C T q N).slice (Pi.single 0 c)).exists_nearby_value_with_bounded_finset ζ =
      (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons c ζ) := by
  have key : ∀ v : Space_1 (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, BoundaryClosedFlags.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem fiber_sum_eq_iterated_sum (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (fiber_power_flags C T q N).Ω) (x : B) :
    ((fiber_power_flags C T q N).slice (Pi.single 0 (C.p x 0))).paired_integrals_eq_diagonal G =
      ∑' x' : C.exists_nearby_value_with_bounded_finset (C.p x), (exists_joint_modular_model (fiber_flags C T q x') N).paired_integrals_eq_diagonal fun y => G (x', y) := by
  have hf : C.exists_nearby_value_with_bounded_finset (C.p x) = C.exists_nearby_value_with_bounded_finset (fun _ => C.p x 0) := congrArg C.exists_nearby_value_with_bounded_finset (fin_one_fun_eq_const C.p x)
  rw [hf]
  calc ((fiber_power_flags C T q N).slice (Pi.single 0 (C.p x 0))).paired_integrals_eq_diagonal G
      = ∫⁻ ζ, ∑' z : (fiber_power_flags C T q N).exists_nearby_value_with_bounded_finset (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [fiber_eq_power_fiber_cons]
    _ = _ := fiber_power_tsum_cons l hS hG (C.p x 0)

theorem slice_discriminant_ne_zero (hS : boundary_flags_compatible C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((fiber_power_flags C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, wed_100⟩ : ∃ v : Space_1 1, MvPolynomial.eval v (fiber_flags C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [eval_slice_discriminant, map_zero, fiber_power_discriminant_eval] at h1
  rw [fiber_discriminant_eval] at wed_100
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← fin_one_fun_eq_const C.p x]
    exact hS.1.2.1 x hx
  · simpa using wed_100

theorem differentiable_germ_on_fiber_1 (l : EquivariantRadialContraction) (hS : boundary_flags_compatible C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (fiber_power_flags C T q N).DifferentiablePointGerm F) :
    (exists_joint_modular_model (fiber_flags C T q x) N).DifferentiablePointGerm fun y => F (x, y) := by
  have exists_bounded_automorphy_factor_1 := ((l.slice N _ (fiber_power_flags C T q N) (fiber_power_radial_contraction l hS N)).2 _
    (slice_discriminant_ne_zero hS hx)).2.2.1 F hF
  intro O σ hσ
  refine exists_bounded_automorphy_factor_1 O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [fiber_power_flags, Fin.succ_ne_zero]

theorem prime_specialization_of_uniformizer : fiber_power_formula_of_radial_contraction := by
  intro l N B Y _ _ C T q hS
  exact ⟨fiber_power_radial_contraction l hS N, fun G hG => iterated_fiber_sum l hS N hG, fun x hx =>
    ⟨fiber_radial_contraction l hS hx, joint_radial_contraction l (fiber_radial_contraction l hS hx) N, slice_discriminant_ne_zero hS hx,
      fun F hF => differentiable_germ_on_fiber_1 l hS hx hF, fun G hG => fiber_sum_eq_iterated_sum l hS hG x⟩⟩

end analytic_extension_condition_holds_2

theorem analytic_extension_condition_holds_2 : fiber_power_formula_of_radial_contraction := by
  exact analytic_extension_condition_holds_2.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
